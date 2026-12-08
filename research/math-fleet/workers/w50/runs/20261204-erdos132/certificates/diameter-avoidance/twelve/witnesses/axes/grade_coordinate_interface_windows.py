"""Check both original twelve-site observer implications against their coordinate-chart source closure."""
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

LOADER = Path("research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py")
RUNS = (
    (48056704794, "w50-native-reflected-observers"),
    (48019401431, "w50-native-repaired-chart"),
    (48019095981, "w50-native-reflected-observers"),
    (48022584555, "w50-measured-observer-obstruction"),
    (48021888814, "w50-measured-observer-obstruction"),
    (48020086384, "w50-integral-observer-obstruction"),
    (48020838450, "w50-all-chord-ranks"),
    (48011349991, "w50-packed-observer-archives"),
    (48009492935, "w50-packed-observer-archives"),
    (48003785172, "w50-packed-observer-archives"),
    (48001177520, "w50-stock-observer-chart"),
)
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"


def head(path):
    return subprocess.check_output(["git","-C",path,"rev-parse","HEAD"],text=True).strip()


def main():
    workspace=Path.cwd()
    here=Path(__file__).resolve().parent
    out=Path(os.environ["RUNNER_TEMP"])/"coordinate-observer-interface"
    out.mkdir(exist_ok=True)
    assert head(workspace/"harness")==os.environ["GITHUB_SHA"]
    lock=json.loads((here/"coordinate-interface-sources.json").read_bytes())
    for provider,row in lock["providers"].items():
        if provider!="generated":
            assert head(workspace/provider)==row["commit"]
    loader=workspace/"native-loader"/LOADER
    assert head(workspace/"native-loader")=="4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
    assert subprocess.check_output(["git","-C",workspace/"native-loader","hash-object",loader],text=True).strip()=="8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
    formal=workspace/"formal"
    assert head(formal)==FORMAL
    cmd=[sys.executable,"-X","utf8","-I",str(here/"grade_coordinate_interface.py"),
         "--workspace",str(workspace),"--output",str(out)]
    subprocess.run([*cmd,"--sources-only"],check=True)
    api=runpy.run_path(str(loader))
    api["TEMP"].mkdir(exist_ok=True)
    lean=api["toolchain"]()
    os.environ["PATH"]=str(lean.parent)+os.pathsep+os.environ["PATH"]
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    with (out/"mathlib-cache.log").open("wb") as log:
        subprocess.run([lean.parent/"lake.exe","exe","cache","get"],cwd=formal,check=True,stdout=log,stderr=subprocess.STDOUT)
    packages=formal/".lake/packages"
    assert head(packages/"mathlib")=="0df444a360eaa60ab8c11dca51a86af692955474"
    os.environ["PATH"]=os.pathsep.join([os.environ["PATH"],*map(str,packages.glob("*/.lake/build/bin"))])
    cmd.extend(["--lean",str(lean),"--formal",str(formal)])
    artifacts={}
    for run,prefix in RUNS:
        name=f"{prefix}-{run}"
        target=out.parent/f"observer-cache-{run}"
        query=subprocess.run(["gh","api",f"repos/tharunekam/math-work/actions/runs/{run}/artifacts"],
                             capture_output=True,text=True)
        if query.returncode:
            artifacts[name]={"available":False,"listing_exit":query.returncode}
            continue
        matches=[a for a in json.loads(query.stdout)["artifacts"] if a["name"]==name and not a["expired"]]
        if not matches:
            artifacts[name]={"available":False}
            continue
        assert len(matches)==1
        download=subprocess.run(["gh","run","download",str(run),"--repo","tharunekam/math-work",
                                 "--name",name,"--dir",str(target)])
        available=download.returncode==0 and (target/"receipt.json").is_file()
        artifacts[name]={"available":available,"download_exit":download.returncode,"artifact_id":matches[0]["id"]}
        if available:
            cmd.extend(["--cache",str(target)])
    run_record={"harness":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"lean":version,
                "providers":lock["providers"],"artifacts":artifacts,"command":cmd}
    record=out/"grade-run.json"
    record.write_text(json.dumps(run_record,indent=2)+"\n",encoding="utf-8")
    result=subprocess.run(cmd)
    run_record["exit"]=result.returncode
    record.write_text(json.dumps(run_record,indent=2)+"\n",encoding="utf-8")
    raise SystemExit(result.returncode)


if __name__=="__main__":
    main()
