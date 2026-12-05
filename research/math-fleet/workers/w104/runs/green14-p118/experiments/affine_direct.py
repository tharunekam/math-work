"""Emit one compact refutation tree whose nodes store only a row or a branch point."""
from pathlib import Path
import json,sys
from make_probe_branch import literal_list

def generate(trace,case):
    rowset=sorted({(v[1],v[2]) for v in trace['nodes'] if v[0]!='branch'})
    rn={v:'r'+str(i) for i,v in enumerate(rowset)}
    source=['import AffineTrace','namespace Green14Direct.Compact'+str(case),
            'set_option maxRecDepth 40000','set_option maxHeartbeats 0','set_option exponentiation.threshold 1024',
            'def pins : List (Fin 218 × Bool) := '+literal_list(trace['pins'])]
    for (a,d),n in rn.items():
        mask=sum(1<<(a+i*d) for i in range(15))
        source.append(f'def {n} : AffineRow := ⟨boardRow {a} {d},{hex(mask)},by decide +kernel⟩')
    for i,(tag,*v) in enumerate(trace['nodes']):
        if tag=='branch':rhs=f'.branch {v[0]} t{v[1]} t{v[2]}'
        elif tag=='singleton':rhs=f'.force {rn[v[0],v[1]]} {v[2]} t{v[3]}'
        else:rhs=f'.empty {rn[v[0],v[1]]}'
        source.append(f'def t{i} : AffineTrace := {rhs}')
    source.extend([f'theorem completed : SolvedPins pins := affine_solves pins t{trace["root"]} (by decide +kernel)',
                   '#print axioms completed','end Green14Direct.Compact'+str(case)])
    return '\n'.join(source)+'\n'
if __name__=='__main__':
    root=Path(sys.argv[1]);case=int(sys.argv[2])
    out=root/f'CompactAffine{case}.lean'
    text=generate(json.loads((root/f'graphtrace-{case}.json').read_bytes()),case)
    out.write_text(text);print(out.name,len(text.encode()),flush=True)
