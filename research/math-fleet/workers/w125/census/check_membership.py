"""Check the latest complete census against the exact upstream sequence definition."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

packet=Path(__file__).resolve().parent
formal, results=(Path(s).resolve() for s in sys.argv[1:])
canonical=packet.parent/"runs/a087597/catalogue-inputs/statements/oeis-a087597.lean"
assert hashlib.sha256(canonical.read_bytes()).hexdigest()=="e2243da71d74f9d226d6259c76ccd6c236c9097fdce10708809a3e718b75855c"
latest=max(packet.glob("Census[0-9]*.lean"), key=lambda f:int(f.stem.removeprefix("Census")))
source=latest.read_text()
assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", source)
expected=set(re.findall(r"^#print axioms (\S+)$",source, re.M))
assert len(expected)>=2
receipt=[]
for name, data in [("OMAStatements/S_oeis_a087597",canonical), (latest.stem,latest)]:
    target=formal/(name+".lean")
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(data.read_bytes())
    olean=Path(".lake/build/lib/lean")/(name+".olean")
    (formal/olean.parent).mkdir(parents=True,exist_ok=True)
    command=["lake","env","lean","-j2","-o",str(olean),name+".lean"]
    r=subprocess.run(command,cwd=formal,capture_output=True,text=True)
    log=r.stdout+r.stderr
    print(log, flush=True)
    receipt.append({"source":name,"sha256":hashlib.sha256(data.read_bytes()).hexdigest(),
                    "command":command,"exit_code":r.returncode,"stdout":r.stdout,"stderr":r.stderr})
    (results/"census-kernel.json").write_text(json.dumps(receipt,indent=2)+"\n")
    r.check_returncode()
    if name==latest.stem:
        found=set()
        for line in log.splitlines():
            m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
            assert m and set(m[2].split(", ")) <= {"propext","Quot.sound","Classical.choice"}, line
            found.add(m[1])
        assert found==expected and len(log.splitlines())==len(expected)
