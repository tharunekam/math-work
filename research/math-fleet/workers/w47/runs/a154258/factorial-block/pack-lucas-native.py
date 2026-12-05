"""Recheck the exact emitted declaration texts in one import environment."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("certificate",type=Path)
parser.add_argument("out",type=Path)
options=parser.parse_args()
packet=Path(__file__).resolve().parent
out=options.out
subprocess.run([sys.executable, packet/"emit-lucas.py", options.certificate, out],check=True)
names=["LucasLeaves",*(p.stem for p in sorted(out.glob("LucasGroup*.lean"))),"HardBlock"]
source="module\n\npublic import LucasCheck\npublic import Mathlib.Data.Nat.Fib.Basic\n\n"
source+="public section\nnamespace A154258.Block.Lucas\n\n"
manifest=[]
for name in names:
    path=out/(name+".lean")
    original=path.read_text()
    match=re.fullmatch(r"module\n\n(?:public import [\w.]+\n)+\npublic section\nnamespace A154258\.Block\.Lucas\n\n([\s\S]*)\n\nend A154258\.Block\.Lucas\n((?:\n#print axioms [\w.]+\n)*)",original)
    assert match,name
    body=match.group(1)
    source+=body+"\n\n"
    manifest.append(dict(name=name,source_sha256=hashlib.sha256(original.encode()).hexdigest(),
                         exact_declarations_sha256=hashlib.sha256(body.encode()).hexdigest()))
source+="end A154258.Block.Lucas\n\n"
source+="#print axioms A154258.Block.Lucas.prime_of_checks\n"
source+=match.group(2)
(out/"LucasCombined.lean").write_text(source)
(out/"LucasCombined-sources.json").write_text(json.dumps(manifest,indent=2)+"\n")
