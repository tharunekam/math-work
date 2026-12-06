"""Grade the sparse odd/even core reductions and the physical hereditary projection."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from verify_native_incidence import checked_archive, PACKET, sha


def main():
    root = Path(os.environ["GITHUB_WORKSPACE"])
    env = dict(os.environ)
    geom = checked_archive(root)
    if not (geom/"NineTenReduction.olean").is_file():
        raise ValueError("missing the real distance-spectrum definition")
    out = root/"checked-sparse-geometry"
    out.mkdir()
    env["LEAN_PATH"] = os.pathsep.join([str(out), str(geom),
        *(str(Path(x).resolve()) for x in os.environ["LEAN_PATH"].split(os.pathsep) if x)])
    lean = subprocess.check_output(["lean.exe","--version"],text=True).strip()
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in lean:
        raise ValueError("wrong stock compiler")
    records = {}
    sources = [
        ("prior","incidence/IncidenceBudget"),("prior","incidence/CircleIncidence"),
        ("prior","rings/SeparatedCircles"),("prior","rings/TwoRingGeometry"),
        ("prior","incidence/PinnedIncidences"),("prior","finite/ScarceColourCover"),
        ("prior","finite/OddRareMass"),("evidence","certificates/five-colour/SparseOddCore"),
        ("evidence","certificates/five-colour/SparseTenCore"),
        ("evidence","certificates/five-colour/HereditaryColourCore"),
        ("evidence","certificates/five-colour/HereditaryDecision"),
        ("evidence","certificates/five-colour/HereditaryGeometry")]
    for checkout, relative in sources:
        name = Path(relative).name
        file = name+".lean"
        shutil.copyfile(root/checkout/PACKET/(relative+".lean"),out/file)
        command = ["lean.exe","-j1","-o",name+".olean",file]
        print(sha(out/file),file,"\n+"," ".join(command),flush=True)
        grade = subprocess.run(command,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (out/(name+".log")).write_bytes(grade.stdout)
        print(grade.stdout.decode("utf-8-sig"),end="",flush=True)
        grade.check_returncode()
        subprocess.run([sys.executable,str(root/"evidence"/PACKET/"checks/audit_lean_log.py"),
                        str(out/file),str(out/(name+".log"))],check=True)
        records[name] = {"command":command,"source_sha256":sha(out/file),"object_sha256":sha(out/(name+".olean")),
                         "log_sha256":sha(out/(name+".log")),"exit":0}
    (out/"witness.json").write_text(json.dumps({"lean":lean,"modules":records,"exit":0},indent=2)+"\n")
    print("Sparse counterexample and hereditary Euclidean reductions passed, exit status 0",flush=True)


if __name__ == "__main__":
    main()
