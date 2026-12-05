"""Render a full square-packing witness as a standalone upstream Lean submission.

Input: {"n": N, "squares": [{"side": s, "tiles": [[k,x,y,w,h], ...]}, ...]}.
The half-square searches also emit [side, tiles] pairs, which are accepted.
"""
import argparse
import json
from pathlib import Path

def natural(value,name):
    if type(value) is not int or value<0:
        raise ValueError(f'{name} must be a nonnegative integer')
    return value

def read_witness(data):
    n=natural(data['n'],'n')
    sides=[];table={}
    if len(data['squares'])<2:raise ValueError('At least two squares are required')
    for i,entry in enumerate(data['squares']):
        s,boxes=(entry['side'],entry['tiles']) if isinstance(entry,dict) else entry
        s=natural(s,'side')
        if not s or s%2:raise ValueError('Square sides must be positive and even')
        sides.append(s)
        prior=[];area=0
        for box in boxes:
            k,x,y,w,h=(natural(v,'box coordinate') for v in box)
            if k not in range(1,n+1) or k in table:
                raise ValueError(f'Invalid or repeated label {k}')
            if sorted((w,h))!=[k,k+1] or x+w>s or y+h>s:
                raise ValueError(f'Invalid bounds or dimensions for tile {k}')
            for X,Y,W,H in prior:
                if not (x+w<=X or X+W<=x or y+h<=Y or Y+H<=y):
                    raise ValueError(f'Tile {k} overlaps a prior tile in square {i}')
            prior.append((x,y,w,h));area+=w*h
            table[k]=(i,x,y,w==k)
        if area!=s*s:raise ValueError(f'Square {i} has incomplete area')
    if sorted(table)!=list(range(1,n+1)):raise ValueError('Labels must be exactly 1 through n')
    return n,sides,table

def render(data):
    n,sides,table=read_witness(data)
    bridge=Path(__file__).with_name('Bridge.lean').read_text().rstrip()
    g=len(sides)-2
    lines=[bridge,'','namespace OblongCertificateWitness','open OblongCertificate','',
           f'private def t (i : Fin ({g}+2)) : ℕ :=','  match i.val with']
    lines.extend(f'  | {i} => {s//2-1}' for i,s in enumerate(sides))
    lines.extend(['  | _ => 0','',f'private def row : ℕ → Entry {g}'])
    for k,(i,x,y,up) in sorted(table.items()):
        lines.append(f'  | {k} => ⟨{i}, {x}, {y}, {str(up).lower()}⟩')
    lines.extend(['  | _ => ⟨0, 0, 0, true⟩','','end OblongCertificateWitness','',
                  'set_option maxRecDepth 32768 in','set_option maxHeartbeats 8000000 in',
                  'theorem OMA.solution : OMA.R_mo_314229_R1.H2 := by',
                  f'  apply OblongCertificate.ofTables {n} {g} OblongCertificateWitness.t OblongCertificateWitness.row',
                  '  · decide','  · unfold OblongCertificate.Bounds','    decide',
                  '  · unfold OblongCertificate.Separated','    decide'])
    return '\n'.join(lines)+'\n'

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('certificate',type=Path);a=p.parse_args()
    print(render(json.loads(a.certificate.read_text())),end='')
