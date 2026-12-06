"""Build the exact seven-file bounded graph packet from independently reversible graph tables."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from packed_tables import build as build_packed
from packed_tables import pack_tables


def sha(data):
    return hashlib.sha256(data).hexdigest()


def span(source, name):
    pattern = re.compile(r"(?m)^(?:(?:private|protected|noncomputable|partial) )?(?:def|theorem|abbrev|structure|inductive) " + re.escape(name) + r"(?=\s|\{)")
    hits = list(pattern.finditer(source))
    if len(hits) != 1:
        raise ValueError("expected exactly one declaration of " + name)
    first = hits[0].start()
    delimiter = re.compile(r"(?m)^(?:(?:(?:private|protected|noncomputable|partial) )?(?:def|theorem|abbrev|structure|inductive)\b|namespace\b|end\b|open\b|set_option\b|/[-!])")
    following = delimiter.search(source, hits[0].end())
    return first, following.start() if following else len(source)


def declaration(source, name):
    a, b = span(source, name)
    return source[a:b].strip()


def section(source, distance):
    name = "Erdos64BoundedCycles.LocalDistance" + str(distance)
    a = source.index("namespace " + name + "\n")
    terminal = "end " + name + "\n"
    b = source.index(terminal, a) + len(terminal)
    return a, b, source[a:b]


def documented(source, title):
    imports = list(re.finditer(r"(?m)^import [^\n]+\n", source))
    if not imports:
        raise ValueError("no imports in generated proof file")
    stop = imports[-1].end()
    if source[stop:].lstrip().startswith("/-!"):
        return source
    return source[:stop] + "\n/-! " + title + " -/\n" + source[stop:]


def root_source(worker, original):
    generic = (worker / "explicit/ExplicitGraphCore.lean").read_bytes().decode("utf-8")
    names = {
        "edgeCoordinates": ("edgeCoordinateWord","edgeAt"),
        "coordinates_at_index": ("coordinates_at_index",),
        "sparseCopy": ("sparseCopy",), "sparseCopy_sound": ("sparseCopy_sound",),
        "DecodedGraph": ("DecodedGraph",), "subsetRowFields": ("explicitChanges","subsetRowFields"),
        "reversedClosingPath": ("reversedClosingPath",),
        "sharedRanklessResidual": ("sharedRanklessResidual",), "sharedAutomaticResidual": ("sharedAutomaticResidual",),
        "sharedRanklessActions": ("sharedRanklessActions",), "sharedAutomaticActions": ("sharedAutomaticActions",),
    }
    source = original
    for old, replacements in names.items():
        a, b = span(source, old)
        body = "\n\n".join(declaration(generic,name) for name in replacements)
        source = source[:a] + body + "\n\n" + source[b:]
    helpers=[]
    for name in ("BitParallelReach","BitTriangle"):
        raw=(worker / "lean" / (name + ".lean")).read_bytes().decode("utf-8")
        first=raw.index("namespace W402.")
        helpers.append(raw[first:].strip())
    anchor=re.search(r"(?m)^namespace ",source)
    if anchor is None:
        raise ValueError("missing root namespace")
    source=source[:anchor.start()] + "\n\n".join(helpers) + "\n\n" + source[anchor.start():]
    return source.replace("W402.BitParallelReach","Erdos64BoundedCycles.BitParallelReach").replace(
        "W402.BitTriangle","Erdos64BoundedCycles.BitTriangle")


def build(worker, canonical, packet):
    output=packet / "files"
    output.mkdir(parents=True,exist_ok=True)
    raw_manifest=json.loads((worker / "checker/packed-tables.json").read_bytes())
    positions=json.loads((worker / "checker/explicit-positions.json").read_bytes())
    results=[]
    audits=[]
    with TemporaryDirectory() as directory:
        temp=Path(directory)
        baseline=temp / "packed"
        build_packed(worker,baseline)
        for entry in raw_manifest["files"]:
            path=entry["path"]
            role=entry["role"]
            src=(baseline / path).read_bytes().decode("utf-8")
            if sha(src.encode())!=entry["sha256"]:
                raise ValueError("previous packet source changed")
            if role=="original problem":
                src=root_source(worker,src)
                description="A reduction of the bounded dyadic-cycle problem by the distance between the two marked vertices."
            elif role=="distance five or greater":
                description="Reduction for marked vertices at distance at least five."
            else:
                distances=range(6,10) if role=="distance six or greater" else [int(role.split()[-1])]
                for d in distances:
                    a,b,old=section(src,d)
                    original=temp / ("original" + str(d) + ".lean")
                    fields=temp / ("fields" + str(d) + ".lean")
                    script=worker / "search/recover_explicit.mjs"
                    subprocess.run(["node",script,"original",baseline / path,str(d),original],check=True)
                    subprocess.run(["node",worker / "search/direct_positions.mjs",original,
                        worker / f"search/certificates/near-distance{d}.json.gz",fields,
                        worker / "checker/explicit-positions.json",str(d)],check=True)
                    rendered,_=pack_tables(fields.read_bytes().decode("utf-8"))
                    target=next(x for x in positions["targets"] if x["distance"]==d)
                    constructor="sharedAutomaticActions" if d==4 else "sharedRanklessActions"
                    before=constructor + " i r.pivot r.neighborhoods r.seen"
                    if rendered.count(before)!=1:
                        raise ValueError("unexpected direct action constructor")
                    rendered=re.sub(r"^import PairedCore4?\n","import ExplicitGraphCore\n",rendered,count=1)
                    rendered=rendered.replace(before,before.replace("r.neighborhoods r.seen","r.neighborhoods r.matrix r.seen"))
                    if sha(rendered.encode())!=target["sha256"] or len(rendered.encode())!=target["bytes"]:
                        raise ValueError("direct module digest mismatch")
                    _,_,new=section(rendered,d)
                    src=src[:a]+new+src[b:]
                description="The finite bounded graph certificate for marked vertices at " + role + "."
            src=documented(src,description)
            raw=src.encode("utf-8")
            if len(raw)>512*1024 or b'"' in raw or re.search(rb"\b(?:sorry|admit|axiom)\b",raw):
                raise ValueError("invalid canonical proof surface for " + path)
            dest=output / path
            dest.parent.mkdir(parents=True,exist_ok=True)
            dest.write_bytes(raw)
            if (canonical / path).exists():
                raise ValueError("selected file already exists on the canonical base")
            top=canonical / path
            top.parent.mkdir(parents=True,exist_ok=True)
            top.write_bytes(raw)
            results.append(dict(path=path,role=role,bytes=len(raw),sha256=sha(raw)))
        for entry in results:
            path=entry["path"]
            run=subprocess.run([sys.executable,"-I","-X","utf8","tools/lint.py",path,"data/catalog.json"],
                               cwd=canonical,capture_output=True)
            receipt=packet / "lint" / (Path(path).name + ".json")
            receipt.parent.mkdir(exist_ok=True)
            receipt.write_bytes(run.stdout)
            receipt.with_suffix(".stderr.log").write_bytes(run.stderr)
            if run.returncode or not json.loads(run.stdout)["ok"]:
                message=(run.stdout + run.stderr).decode("utf-8",errors="replace")
                raise ValueError(f"canonical lint exited {run.returncode} for {path}: {message}")
            role=entry["role"]
            if role in ("original problem","distance five or greater"):
                continue
            for d in (range(6,10) if role=="distance six or greater" else [int(role.split()[-1])]):
                prior=temp / ("original" + str(d) + ".lean")
                audit=subprocess.check_output(["node",worker / "search/recover_explicit.mjs","audit",
                    output / path,str(d),prior,worker / "checker/explicit-positions.json"])
                obj=json.loads(audit)
                audits.append(obj)
                (packet / ("distance" + str(d) + "-audit.json")).write_bytes(audit)
    if len(results)!=7 or len(audits)!=8 or sum(x["rows"] for x in audits)!=71134 or sum(x["branch_witnesses"] for x in audits)!=1228587:
        raise ValueError("incomplete finite replay in the assembled packet")
    paths={x["role"]:x["path"] for x in results}
    selections={"pilot":[paths["original problem"],paths["distance five or greater"],paths["distance six or greater"]]}
    selections.update({"group"+str(d-2):[paths["distance "+str(d)]] for d in range(2,6)})
    for label,files in selections.items():
        (packet / (label+".txt")).write_bytes(("\n".join(files)+"\n").encode())
    summary={"files":results,"exact_rows":71134,"verified_branches":1228587,"stock_acceptance":"pending"}
    (packet / "manifest.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf-8")
    (packet / "sha256.txt").write_bytes("".join(x["sha256"]+"  "+x["path"]+"\n" for x in results).encode())
    print("W402_EXPLICIT_PACKET " + json.dumps(summary,sort_keys=True),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("worker","canonical","packet"):
        parser.add_argument(key,type=Path)
    args=parser.parse_args()
    build(args.worker.resolve(),args.canonical.resolve(),args.packet.resolve())
