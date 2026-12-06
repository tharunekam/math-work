"""Grade five-colour histogram computations and the physical frequency transfer."""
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
    out = root/"checked-five-colour"
    out.mkdir()
    env["LEAN_PATH"] = os.pathsep.join([str(out), str(geom),
        *(str(Path(x).resolve()) for x in os.environ["LEAN_PATH"].split(os.pathsep) if x)])
    lean = subprocess.check_output(["lean.exe","--version"],text=True).strip()
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in lean:
        raise ValueError("wrong stock compiler")
    records = {}
    hashes = {"FiveColourCatalogue":"dd750f7153da6dc07732779918599954bc41149bbd8fd6f7bc303d9d9aed17bd","OddRareMass":"b6c0de2e9732c3957bb99886859371b15deb8aa1d97244272c1b26d8abc3c9f9","FiveColourFrequency":"43a0fafb3a59ebb00d45b56fd93f9b44f4ea0702abdace11ff2f7e027faaa069"}
    for name in hashes:
        file = name+".lean"
        origin = (root/"prior"/PACKET/"finite"/file if name == "OddRareMass"
                  else root/"evidence"/PACKET/"certificates/five-colour"/file)
        shutil.copyfile(origin,out/file)
        if sha(out/file) != hashes[name]:
            raise ValueError("unexpected source for "+name)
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
    (out/"kernel.json").write_text(json.dumps({"lean":lean,"modules":records,"exit":0},indent=2)+"\n")
    print("The five-colour finite selection and geometric histogram transfer passed, exit status 0",flush=True)


if __name__ == "__main__":
    main()
