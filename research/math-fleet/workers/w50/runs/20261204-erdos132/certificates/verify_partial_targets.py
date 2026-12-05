"""Check the precise model or obstruction outcome after a source-verified retained interval."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from attach_retained_targets import attach
from bind_retained_six import numerical
from check_compiled_sources import compile_files
from prepare_kept_support import restore


def digest(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release",type=Path)
    parser.add_argument("work",type=Path)
    args=parser.parse_args()
    spec=json.loads(args.release.read_text())
    src=Path(__file__).resolve().parent
    base=args.work.resolve(); base.mkdir(exist_ok=True,parents=True)
    support,numeric,merged,output=[base/i for i in ["support","numeric","checked-interval","precise"]]
    for folder in [support,numeric,merged,output]:
        folder.mkdir(exist_ok=True)
    a=spec["numeric"]; band=spec["binding"]
    if len(spec["support"])!=21 or not 5359<=a["first"]<=a["last"]<=5469:
        raise ValueError("incomplete approved original support or outside retained interval")
    with TemporaryDirectory() as td:
        tmp=Path(td)
        for part in spec["support"]:
            restore(part,support,tmp)
        numerical(a,numeric,tmp,False)
        archive=tmp/"saved.zip"
        with archive.open("wb") as target:
            subprocess.run(["gh","api",f"repos/tharunekam/math-work/actions/artifacts/{band['id']}/zip"],
                           stdout=target,check=True)
        if digest(archive)!=band["digest"]:
            raise ValueError("incorrect original bound interval SHA-256")
        with ZipFile(archive) as zipped:
            names=set(zipped.namelist())
            producer=json.loads(zipped.read("kept-verified-window.json"))
            if producer["numeric"]!=[a] or producer["support"]!=spec["support"]:
                raise ValueError("binding producer used a different arithmetic interval or predecessor")
            tag=f"KeptSix{a['first']}To{a['last']}"
            manifest=tag+"-manifest.json"
            checked=json.loads(zipped.read(manifest))
            if checked["roots"]!=list(range(a["first"],a["last"]+1)):
                raise ValueError("bound interval omits actual roots")
            for name in checked["order"]:
                if not re.fullmatch(r"KeptSix[0-9]+To[0-9]+(?:Part[0-9]+|Interval)",name):
                    raise ValueError("invalid bound module name")
                receipt=json.loads(zipped.read(name+".checked.json"))
                for suffix in [".lean",".olean",".olean.private",".olean.server"]:
                    target=merged/(name+suffix)
                    target.write_bytes(zipped.read(target.name))
                if (receipt["exit"]!=0 or digest(merged/(name+".olean"))!=receipt["object_sha256"] or
                    digest(merged/(name+".lean"))!=receipt["source_sha256"] or
                    receipt["source_sha256"]!=checked["source_sha256"][name+".lean"]):
                    raise ValueError("the compiled interval is not its original source-audited product")
    fixed={"JoinRootSupport.lean":"6a79156959617ace7f3a8dd9af58abfa616c682d033a0b3ba17f95e0a3f15dae",
           "ProjectionDirectRange.lean":spec["window_source_sha256"]}
    compile_files(shutil.which("lean"),src,[support],support,fixed,["JoinRootSupport","ProjectionDirectRange"])
    attach(src,merged,output,[merged,numeric,support],checked)
    for p in merged.glob("*ExactTargets.lean"):
        shutil.copyfile(p,output/p.name)
    shutil.copyfile(src/"RetainedTerminalTargets.lean",output/"RetainedTerminalTargets.lean")
    shutil.copyfile(args.release,output/"original-inputs.json")
    print(a["last"]-a["first"]+1,"fully checked exact or empty nine-site target sets; exit status 0",flush=True)


if __name__=="__main__":
    main()
