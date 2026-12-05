"""Verify one row at a time, binding each intermediate state's raw masks to the branch tree."""
import argparse
import json
from pathlib import Path
from witness_trace import build

def produce(trace,case):
    original,_=build(trace,case)
    code=[x for x in original.splitlines() if x.startswith('def pins :')]
    terms=[x for x in original.splitlines() if x.startswith('def t')]
    data={}
    def fill(i,r,b):
        assert i not in data
        data[i]=(r,b)
        tag,*v=trace['nodes'][i]
        if tag=='branch':
            p,y,n=v
            fill(y,r|1<<p,b);fill(n,r,b|1<<p)
        elif tag=='singleton':
            p=v[2]
            fill(v[3],r|1<<p,b)
    r=sum(1<<p for p in {p for p,v in trace['pins'] if v})
    b=sum(1<<p for p in {p for p,v in trace['pins'] if not v})
    fill(trace['root'],r,b)
    rows=['import ExplicitWitness',f'namespace Green14Direct.Stepped{case}','set_option maxRecDepth 10000',
          'set_option maxHeartbeats 0',*code]
    for i,(tag,*v) in enumerate(trace['nodes']):
        r,b=data[i];rows.append(f'def s{i} : RawMarks := ⟨{hex(r)},{hex(b)}⟩')
        rows.append(terms[i])
        if tag=='conflict':proof='by decide +kernel'
        elif tag=='singleton':
            proof=f'Bool.and_eq_true.mpr ⟨by decide +kernel,k{v[3]}⟩'
        else:proof=f'Bool.and_eq_true.mpr ⟨k{v[1]},k{v[2]}⟩'
        rows.append(f'theorem k{i} : t{i}.check s{i} = true := {proof}')
    k=trace['root']
    rows.extend([f'theorem close : SolvedPins pins := witness_solves pins t{k} k{k}',
                 '#print axioms close',f'end Green14Direct.Stepped{case}'])
    return '\n'.join(rows)+'\n'

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('trace',type=Path);p.add_argument('case',type=int);p.add_argument('output',type=Path)
    a=p.parse_args();text=produce(json.loads(a.trace.read_bytes()),a.case);a.output.write_text(text)
    print(a.case,len(text.encode()),flush=True)
