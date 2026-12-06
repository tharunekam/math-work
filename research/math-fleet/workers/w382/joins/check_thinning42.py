"""Restore exact native proof objects and connect their original theorem statements."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import sys
import tarfile
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
WORKER=HERE.parent
sys.path[:0]=[str(WORKER/"forest"),str(WORKER/"census")]
from accepted_capacities import restore_capacities
from census22_slices import read_inputs
from check_full22 import COMPILER, artifact, configure, load_base, zip_entry
from collect_checked22 import collect
from compose_thinning42 import compose

CENSUS_RUN=47625789142
CENSUS_WORKER="2d9abd15cd64b3bd12f21a324d1302c387e17c24"


def restore_archive(raw, build):
    seen=set()
    receipt=None
    with tarfile.open(fileobj=BytesIO(raw),mode="r|gz") as tar:
        for item in tar:
            assert item.isfile() and PurePosixPath(item.name).name==item.name and item.name not in seen
            seen.add(item.name)
            member=tar.extractfile(item)
            path=build/item.name
            if path.suffix in (".lean",".olean"):
                if path.exists():
                    if path.suffix==".lean":
                        assert path.read_bytes()==member.read(), item.name
                    # Native objects can differ by platform. The same definition must be in both packages.
                else:
                    with path.open("xb") as stream:
                        shutil.copyfileobj(member,stream)
            elif path.name=="population22-base.json" or path.name.startswith("census22-part-") and path.suffix==".json":
                assert receipt is None
                receipt=json.load(member)
    assert receipt is not None
    assert all(Path(n).with_suffix(".lean").name in seen for n in seen if n.endswith(".olean"))
    return receipt


def load_census_base(build):
    raw,base=artifact(CENSUS_RUN,"census22-original-base",CENSUS_WORKER,wait=False)
    assert base["id"]==15985150079 and base["digest"]=="sha256:82be867a8da2d6f97ab3de4d106d464824c22048a378334ed5e3a7a928a01963"
    record=restore_archive(zip_entry(raw,"census22-base.tar.gz"),build)
    windows=record["compiler"]
    assert COMPILER in windows and "4.33.1" in windows and record["exit_status"]==0 and record["worker"]==CENSUS_WORKER
    restore_capacities(build,windows)
    return windows,base


def load_census(build,plan):
    windows,base=load_census_base(build)
    accepted=json.loads((WORKER/"checker/population22-membership-ranges.json").read_bytes())
    assert accepted["run"]==CENSUS_RUN and accepted["source"]==CENSUS_WORKER
    rows=sorted(accepted["ranges"],key=lambda r:r["index"])
    assert len(rows)==len(plan["ranges"])==32
    for i,(row,(lo,hi)) in enumerate(zip(rows,plan["ranges"])):
        raw,desc=artifact(CENSUS_RUN,f"census22-checked-{i}",CENSUS_WORKER,wait=False)
        assert (row["index"],row["archive_id"],row["archive_digest"])==(i,desc["id"],desc["digest"])
        r=restore_archive(zip_entry(raw,f"census22-part-{i:02}.tar.gz"),build)
        assert r["worker"]==CENSUS_WORKER and int(r["registered_run"])==CENSUS_RUN and r["compiler"]==windows
        assert r["index"]==i and r["exit_status"]==0 and r["profiles"]==row["profiles"]
        assert [v["key"] for v in r["records"]]==list(range(lo,hi))
        assert (build/f"Pop22Range{i:02}.olean").is_file()
    return windows, {"run":CENSUS_RUN,"worker":CENSUS_WORKER,"base_artifact":base["id"],
                     "ranges":[row["archive_id"] for row in rows]}


def load_routing(build,gate,compiler):
    origin=gate["routing"]
    route_run,route_worker=origin["run"],origin["worker"]
    raw,desc=artifact(route_run,"population22-catalogue-reindexing-"+route_worker,route_worker,wait=False)
    assert desc["id"]==origin["id"] and desc["digest"]==origin["digest"]
    with ZipFile(BytesIO(raw)) as zipped:
        seen=set()
        for item in zipped.infolist():
            if item.is_dir():
                continue
            leaf=PurePosixPath(item.filename).name
            assert leaf not in seen
            seen.add(leaf)
            if leaf.startswith("CatalogueRout") and leaf.endswith((".lean",".olean")):
                (build/leaf).write_bytes(zipped.read(item))
            elif leaf=="catalogue-routing.json":
                report=json.loads(zipped.read(item))
    assert report["worker"]==route_worker and int(report["run"])==route_run
    assert report["compiler"]==compiler and report["exit_status"]==0 and report["profiles"]==265779
    assert (build/"CatalogueRouteComplete.olean").is_file()
    return {"run":route_run,"worker":route_worker,"archive":desc["id"],"digest":desc["digest"]}


def ensure(stock,build,prior,module):
    if module=="Std" or (build/(module+".olean")).is_file():
        return
    destination=build/(module+".lean")
    if not destination.exists():
        if module in stock.BASE:
            destination.write_bytes(stock.pinned_input(module,prior)[1])
        else:
            path=next(folder/(module+".lean") for folder in (HERE,WORKER/"census",WORKER/"lean")
                      if (folder/(module+".lean")).is_file())
            shutil.copyfile(path,destination)
    for dep in stock.imports(destination):
        ensure(stock,build,prior,dep)
    stock.kernel(build,module)



def main():
    output,prior,exe=(Path(a).resolve() for a in sys.argv[1:4])
    output.mkdir(parents=True,exist_ok=True)
    stock,version=configure(exe)
    gate_path=WORKER/"checker/thinning42-original-inputs.json"
    final_path=WORKER/"checker/full90-original-inputs.json"
    if final_path.is_file() and not gate_path.is_file():
        raise ValueError("The full interval requires the original 22-point routing archive")
    if not gate_path.is_file():
        build=output/"build"
        build.mkdir()
        _,base=load_census_base(build)
        ensure(stock,build,prior,"ThinDenseHalf")
        ensure(stock,build,prior,"DenseCaseFinish")
        ns="Erdos142Interval90.DenseHalves."
        facts=stock.audit(build,"AuditThinningReduction",[("ThinDenseHalf",ns+n)
                         for n in ("thin_left","upper42_of_thinning")]
            +[("DenseCaseFinish","Erdos142Interval90.DenseFinish.upper_of_dense")])
        receipt={"compiler":version,"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
                 "base_artifact":base["id"],"axioms":facts,"only_conditional_bound":True,"exit_status":0}
        (build/"thinning42-reduction.json").write_text(json.dumps(receipt,indent=2)+"\n")
        print(json.dumps(receipt),flush=True)
        return
    plan,_,_=read_inputs()
    gate=json.loads(gate_path.read_bytes())
    build,_,base=load_base(output,version)
    windows,census=load_census(build,plan)
    routing=load_routing(build,gate,windows)
    ensure(stock,build,prior,"ThinDenseHalf")
    original=json.loads((WORKER/"checker/full22-first-range-roots.json").read_bytes())
    reports=sorted(original["ranges"],key=lambda r:r["index"])
    assert len(reports)==24
    geometry=sha256()
    previous=0
    for i,ref in enumerate(reports):
        row,words=collect(i,output,build,version)
        assert (row["index"],row["artifact"],row["archive_sha256"])==(i,ref["original_artifact"],ref["sha256"])
        assert row["first"]==previous and row["range_kernel_exit_status"]==0
        previous=row["stop"]
        geometry.update(words)
    assert previous==265779 and geometry.hexdigest()==plan["catalogue_sha256"]
    compose(stock,build,version,plan,dict(geometry_base=base["id"],geometry_run=original["run"],
            geometry_sha256=geometry.hexdigest(),membership=census,routing=routing))

    if final_path.is_file():
        from join_verified40 import finish
        finish(stock,version,build,prior,json.loads(final_path.read_bytes()))


if __name__=="__main__":
    main()
