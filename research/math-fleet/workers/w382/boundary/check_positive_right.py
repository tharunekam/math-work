"""Rebuild the original interval capacity and check positive-support theorems on Darwin."""
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent / "census"
sys.path.insert(0, str(CENSUS))
from accepted_capacities import ARTIFACT, SHA256, SOURCE
from native_project import configure
from forward_tables import render_tables


def rebuild(build, prior, executable):
    stock, version, restore = configure(build, prior, executable)
    raw = subprocess.check_output(["gh", "api",
        f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{ARTIFACT}/zip"])
    assert hashlib.sha256(raw).hexdigest() == SHA256
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        paths = {}
        for name in archive.namelist():
            if name.endswith("/"):
                continue
            short = PurePosixPath(name).name
            assert short not in paths
            paths[short] = name
        receipt = json.loads(archive.read(paths["forward-caps.receipt.json"]))
        assert receipt["worker"] == SOURCE and receipt["exit_status"] == 0
        assert stock.COMPILER in receipt["compiler"] and stock.COMPILER in version
        for name, expected in receipt["sources"].items():
            assert name == PurePosixPath(name).name and name.endswith(".lean")
            data = archive.read(paths[name])
            assert hashlib.sha256(data).hexdigest() == expected
            (build / name).write_bytes(data)
    folders = [HERE, CENSUS]+[HERE.parent / d for d in ("lean","halves","forest","unit","extrema","affine","joins")]
    staged=set()
    def copy(module):
        if module in staged or module in stock.BASE or module=="Std":
            return
        staged.add(module)
        path=build/(module+".lean")
        if not path.exists():
            source=next((d/path.name for d in folders if (d/path.name).is_file()),None)
            if source is None:
                raise FileNotFoundError(module)
            shutil.copyfile(source,path)
        for child in stock.imports(path):
            copy(child)
    for module in ("ForwardCap23","SuffixBoundTree","PositiveRight"):
        copy(module)
        restore(module)
    return stock, version


def run(build, prior, executable, fixture):
    stock, version = rebuild(build, prior, executable)
    matched = json.loads((HERE/"direct/positive-kernel.json").read_bytes())[fixture]
    core, population, depth = matched["mask"], matched["population"], matched["depth"]
    assert 0 <= core < 2**45 and 0 < core.bit_count() <= population <= 40
    space = "Erdos142Interval90.SuffixSearch.PositiveProbe"
    header = ["import PositiveRight","import SuffixBoundTree","import ForwardCap23","",
        "namespace "+space,
        "open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema",
        "open Erdos142Interval90.SuffixSearch",
        "set_option maxHeartbeats 0","set_option maxRecDepth 131072",""]
    table = render_tables(90,list(range(90)))
    table = table[:next(i for i,line in enumerate(table) if line.startswith("def fastCap "))]
    base = "Positive90Rules"
    (build/(base+".lean")).write_text("\n".join(header+table+[
        "theorem interval (s : Nat → Bool) (free : Free s 23) : count s 0 23 ≤ 14 :=",
        "  bound_sound ForwardCap23.all free 0 23 (by decide)",
        "", "end "+space, ""]),encoding="utf-8",newline="\n")
    stock.kernel(build,base)
    module="Positive90Case"+str(fixture)
    lines=["import "+base, "", "namespace "+space, "open FourTermInterval FourTermInterval.Extrema",
        "open Erdos142Interval90.SuffixSearch", "set_option maxRecDepth 131072",
        "set_option maxHeartbeats 0", "",
        f"private theorem closed : rightCheck (score (refinedCap {depth})) rows {population} {core} = true := by",
        "  decide +kernel", "",
        f"theorem result{fixture} {{s : Nat → Bool}} (free : Free s 90) (size : count s 0 45 = {population})",
        f"    (retained : ∀ i < 45, (Nat.testBit {core}) i = true → s i = true) : count s 0 90 ≤ 40 :=",
        f"  upper_of_contained free size (by decide) (by decide : {core} < 2^45) retained",
        f"    (score_valid (refined_oracle interval {depth})) rows closed", "", "end "+space, ""]
    (build/(module+".lean")).write_text("\n".join(lines),encoding="utf-8",newline="\n")
    stock.kernel(build,module)
    names=[("PhysicalSuffixSearch","Erdos142Interval90.SuffixSearch.population_bound"),
           ("SuffixCapacity","Erdos142Interval90.SuffixSearch.refined_oracle"),
           ("SuffixBoundTree","Erdos142Interval90.SuffixSearch.BoundTree.oracle"),
           ("PositiveRight","Erdos142Interval90.SuffixSearch.upper_of_contained"),
           (module,space+".result"+str(fixture))]
    audit=stock.audit(build,"Positive90Audit",names)
    receipt={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
             "fixture":matched,"source_capacity_archive":SHA256,"exit_status":0,"axioms":audit}
    (build/"positive-kernel.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(receipt),flush=True)

if __name__=="__main__":
    run(*(Path(x).resolve() for x in sys.argv[1:4]),int(sys.argv[4]))
