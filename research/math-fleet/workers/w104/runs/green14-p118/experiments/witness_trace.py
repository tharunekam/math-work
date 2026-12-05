"""Explain each of the fourteen or fifteen blue cells using a pinned blue or one red pair."""
import argparse
import json
from pathlib import Path

from make_probe_branch import literal_list

def build(trace,case):
    pins=trace['pins']
    root=trace['root']
    rows=trace['nodes']
    hints={}
    absolute=0
    def visit(i,red,blue):
        nonlocal absolute
        tag,*args=rows[i]
        if tag=='branch':
            q,yes,no=args
            visit(yes,red|{q},blue)
            visit(no,red,blue|{q})
            return
        a,d=args[:2]
        skip=args[2] if tag=='singleton' else None
        word=0
        for j in range(15):
            q=a+d*j
            if q==skip or q in blue:
                continue
            found=None
            for r in sorted(red):
                for s in [2*r-q,2*q-r,(r+q)//2]:
                    if s not in red or s==r or r==q or s==q:
                        continue
                    u,v,w=sorted([r,s,q])
                    if w-v==v-u:
                        found=u+256*(v-u)
                        break
                if found is not None:
                    break
            if found is None:
                raise ValueError((i,q,'no witness from the actual path'))
            absolute+=1
            word|=found<<(16*j)
        hints[i]=word
        if skip is not None:
            visit(args[3],red|{skip},blue)
    visit(root,{q for q,v in pins if v},{q for q,v in pins if not v})
    out=['import ExplicitWitness',f'namespace Green14Direct.Residual{case}',
         'set_option maxRecDepth 30000','set_option maxHeartbeats 0',
         'def pins : List (Fin 218 × Bool) := '+literal_list(pins)]
    for i,(tag,*x) in enumerate(rows):
        if tag=='branch':
            value=f'.branch {x[0]} t{x[1]} t{x[2]}'
        else:
            args=f'(boardRow {x[0]} {x[1]})'
            value=(f'.conflict {args} {hex(hints[i])}' if tag=='conflict' else
                   f'.singleton {args} {x[2]} {hex(hints[i])} t{x[3]}')
        out.append(f'def t{i} : WitnessTrace := {value}')
    out.extend([f'theorem close : SolvedPins pins := witness_solves pins t{root} (by decide +kernel)',
                '#print axioms close',f'end Green14Direct.Residual{case}'])
    return '\n'.join(out)+'\n',absolute

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('trace',type=Path);p.add_argument('case',type=int);p.add_argument('output',type=Path)
    args=p.parse_args()
    text,number=build(json.loads(args.trace.read_bytes()),args.case)
    args.output.write_text(text)
    print('source bytes',len(text.encode()),'red-pair explanations',number,flush=True)
