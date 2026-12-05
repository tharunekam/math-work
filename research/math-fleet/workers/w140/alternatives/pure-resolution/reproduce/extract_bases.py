"""Recover the input-clause decoder for an arbitrary verified W140 trace."""
from argparse import ArgumentParser
from pathlib import Path
import sys

parser=ArgumentParser(description=__doc__)
for n in ['package','cnf','trace','out']:parser.add_argument(n,type=Path)
a=parser.parse_args()
sys.path.insert(0,str(a.package.resolve()))
from build import numeric_rules
from inputs import original
ids,clauses,rows,b=original(a.cnf,a.trace)
rules=numeric_rules(a.cnf.read_bytes(),[i-1 for i in ids[:b]],clauses)
template=(a.package/'Replay.lean.in').read_text().split('@@LITERALS@@',1)[0]
a.out.write_text(template.replace('@@RULES@@','\n'.join(rules)))
print('rows',b,'bytes',a.out.stat().st_size)
