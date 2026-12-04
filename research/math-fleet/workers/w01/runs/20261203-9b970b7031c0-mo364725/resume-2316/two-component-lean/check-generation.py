"""Replay all generated Lean tables in a fresh directory and compare every emitted byte."""
import shutil, subprocess, sys, tempfile
from pathlib import Path
root=Path(__file__).parent.resolve()
scripts=['generate.py','advance.py','covergen.py','survivor_gen.py','auditgen.py']
handwritten=['Semantics.lean','Classification.lean','Main.lean','Necessary.lean','TypeAudit.lean','modules.txt']
with tempfile.TemporaryDirectory(dir=root) as scratch:
    dest=Path(scratch)
    for name in scripts+handwritten:shutil.copyfile(root/name,dest/name)
    for s in scripts:subprocess.run([sys.executable,str(dest/s)],check=True)
    emitted=sorted(x for x in dest.glob('*.lean') if x.name not in handwritten)
    for x in emitted:
        if x.read_bytes() != (root/x.name).read_bytes():raise SystemExit('generation mismatch: '+x.name)
    print(f'{len(emitted)} generated Lean modules match the checked sources byte for byte.')
