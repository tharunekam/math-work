"""Emit one small positive Lean certificate for each of the 18 seven-vertex cores."""
import argparse
import gzip
from itertools import combinations
import json
from pathlib import Path
from seven_catalogue import check,edge


def codes_for(E,fs):
    colours=[sum(c<<(2*v) for v,c in enumerate(f)) for f in fs]
    rows=[]
    for s in range(128):
        S=[v for v in range(7) if s >> v & 1]
        t=next((q for q in combinations(S,3) if all(edge(E,i,j) for i,j in combinations(q,2))),None)
        if t is not None:
            i,j,k=t
            rows.append(1|(i<<1)|(j<<4)|(k<<7))
            continue
        bad=[]
        w=0
        for i,f in enumerate(fs):
            used={f[v] for v in S}
            colour=next((k for k in range(4) if k not in used),None)
            if colour is None:
                bad.append(i)
            else:
                w |= colour << (7+2*i)
        if len(bad)>2:
            raise ValueError('family fails its two exceptions bound')
        bad.extend([0]*(2-len(bad)))
        rows.append(w|(bad[0]<<1)|(bad[1]<<4))
    return colours,rows


def array(values):
    return '#['+','.join(map(str,values))+']'


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate',type=Path)
    p.add_argument('output_directory',type=Path)
    a=p.parse_args()
    with gzip.open(a.certificate,'rt') as f:
        data=json.load(f)
    check(data)
    a.output_directory.mkdir(parents=True,exist_ok=True)
    ids=[]
    for E,r in zip(data['levels'][-1],data['witnesses']):
        if 'family' not in r:
            continue
        colours,rows=codes_for(E,r['family'])
        stem=f'SevenCore{E}'
        text=f"""module
prelude
public import W868Draft.SevenFamilyCert

@[expose] public section

namespace W868.SevenFamily

private def colours : Array Nat := {array(colours)}
private def neighbours : Array Nat := {array(rows)}

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
theorem family{E} : HasFamily (fun i j => adjacent {E} i j = true) :=
  checked_family {E} colours neighbours (by decide) (by decide)

end W868.SevenFamily

#print axioms W868.SevenFamily.family{E}
"""
        (a.output_directory/(stem+'.lean')).write_text(text)
        ids.append(E)
    print(' '.join(map(str,ids)))


if __name__=='__main__':
    main()
