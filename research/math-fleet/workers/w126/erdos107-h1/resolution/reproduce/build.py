"""Reproduce the W126 direct resolution and 47-block sources from the fixed W93 input file."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import gzip,tempfile
from assemble_pure import assemble
from blocks import blocks
from inputs import original
from rules import numeric_rules
D=Path(__file__).resolve().parent
def checked(data,expected):
    got=sha256(data).hexdigest()
    if got!=expected:raise ValueError(f'SHA-256 mismatch: {got} versus {expected}')
p=ArgumentParser(description=__doc__)
for x in ['w93_direct','cnf','trace','corrected_w134','direct','blocked']:p.add_argument(x,type=Path)
a=p.parse_args()
checked(a.w93_direct.read_bytes(),'eb909d9d140a793f1073810ee5c33d2ea08450b1e17a386f3c6155939591b289')
checked(a.cnf.read_bytes(),'6348bd141690d28532df0e78a9156add3f7bec634fd133fada1257ca56131613')
checked(gzip.decompress(a.trace.read_bytes()),'e5b77036338e6ad6da0b6a22d9209cdf898d232fe8abe8703c1b0e284154cd19')
checked(a.corrected_w134.read_bytes(),'4e31a12d2047f75e11fbd19c1fa6a78209435042e5329cfbc4dc4a1a391dee71')
ids,cs,_,b=original(a.cnf,a.trace)
g=numeric_rules(a.cnf.read_bytes(),[x-1 for x in ids[:b]],cs)
template=(D/'RuleDecode.lean.in').read_text().strip()+'\n'
s=a.w93_direct.read_text();r=s[s.index('def reason0 :'):s.index('def db (i : Nat)')]
r+=f'def parents (j : Nat) : List Nat :=\n  if j < {b} then [] else reasonList (j - {b})\n'
with tempfile.TemporaryDirectory(dir=a.direct.resolve().parent) as t:
    root=Path(t);base=root/'base';parents=root/'parents'
    base.write_text(template.replace('@@RULES@@','\n'.join(g)));parents.write_text(r)
    out=assemble(a.w93_direct,base,parents,a.corrected_w134,D/'DirectReplay.lean.in')
checked(out.encode(),'ad4ce2a2c4f550975ae1483771879231ecfb256a6d67ff4a161c968777ce8560')
a.direct.write_text(out)
out,_=blocks(a.direct,a.cnf,a.trace,128)
checked(out.encode(),'ae17703c466ece2eaee28304fbdf1add5bf511bf7e0b23e742b039aaec362b7f')
a.blocked.write_text(out)
