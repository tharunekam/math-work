from pathlib import Path
import argparse
import re
parser=argparse.ArgumentParser(description="Generate explicit Lean recurrence and witness interval proofs.")
parser.add_argument("--inputs",type=Path,default=Path(__file__).resolve().parent/"input-groups")
parser.add_argument("--output",type=Path,default=Path(__file__).resolve().parent)
args=parser.parse_args()
p=args.output
p.mkdir(parents=True,exist_ok=True)
old=args.inputs
groups=[old/f'CoreShell32Group{i:02d}.lean' for i in range(18)]
missing=[str(g) for g in groups if not g.is_file()]
if missing:parser.error('Missing input group '+missing[0])
rows=set()
head='module\nprelude\npublic import CoreShell32Intervals\n\n@[expose] public section\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace A154258.CoreShell32\n\n'
def join(xs):
    if len(xs)==1: return xs[0]
    split=len(xs)//2
    return '(interval_join '+join(xs[:split])+' '+join(xs[split:])+')'
def compile_range(name,pred,begin,end,size):
    out=[]; names=[]
    for k in range(begin,end,size):
        l=min(end-k,size)
        s=f'{name}_{k:03d}'
        out.append(f'theorem {s} : Interval ({pred}) {k} {k+l} :=\n  interval_of_block {k} {l} (by decide +kernel)\n')
        names.append(s)
    out.append(f'theorem {name} : Interval ({pred}) {begin} {end} :=\n  '+join(names)+'\n')
    return '\n'.join(out)
def write(name,source):
    (p/(name+'.lean')).write_text(source+'\nend A154258.CoreShell32\n')
for a in range(0,700,64):
    write(f'CoreShell32Rec{a:03d}', head+compile_range(f'recurrences{a:03d}','recurrenceTest',a,min(a+64,700),16))
recs=[f'CoreShell32Rec{a:03d}' for a in range(0,700,64)]
top=head.replace('public import CoreShell32Intervals','\n'.join('public import '+m for m in recs))
write('CoreShell32AllRec',top+'theorem allRecurrences : Interval recurrenceTest 0 700 :=\n  '+join([f'recurrences{a:03d}' for a in range(0,700,64)])+'\n\n#print axioms allRecurrences\n')
for g in groups:
    for line in g.read_text().splitlines():
        match = re.match(r'def cells(\d+) :',line)
        if not match: continue
        i=int(match[1])
        if i in rows: raise ValueError(f'duplicate row {i}')
        rows.add(i)
        pred=f'fun j => test {i} j ((cells{i:03d}[j]?).getD 0)'
        write(f'CoreShell32Row{i:03d}',head+line+'\n\n'+compile_range(f'row{i:03d}',pred,0,179,8)+'\n#print axioms row'+f'{i:03d}'+'\n')
if rows!=set(range(355)): raise ValueError('Expected exactly rows 0 through 354')
