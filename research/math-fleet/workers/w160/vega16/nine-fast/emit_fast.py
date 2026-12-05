"""Emit the chunked integer circuit for the frozen nine-vertex certificate."""
from itertools import combinations_with_replacement
from pathlib import Path
import json,re,sys
P=Path(__file__).parent
base=P.parent/'nine'
sys.path.insert(0,str(base))
from emit_numeric_lean import packed
from energy_packet import EDGES
WIDTH=22
def data():
    frozen=json.loads((base/'energy-certificate.json').read_text())
    rows=[]
    for h in frozen['halves']:
        adj=[sum(h[j] for a,j in EDGES if a==i)+sum(h[j] for j,a in EDGES if a==i) for i in range(9)]
        rows.append((packed(h,9),packed(h,WIDTH),packed(list(reversed(adj)),WIDTH)))
    return rows
def emit(n=343):
    rows=data();full=(base/'NumericCertificates.lean').read_text()
    chunks=[rows[start:start+16] for start in range(0,len(rows),16)]
    lines=['import Mathlib','','namespace W160FastPacket',
        'def digit (v i : Nat) : Nat := (v >>> (9*i)) % 512',
        'def selected (v i : Nat) : Nat := (v >>> (10*i)) % 1024','']
    for i,group in enumerate(chunks):
        fields=', '.join(f'({a}, {b}, {c})' for a,b,c in group)
        lines.append(f'def rows{i} : Array (Nat × Nat × Nat) := #[{fields}]')
    lines+=['','def row (i : Nat) : Nat × Nat × Nat :=','  match i / 16 with']
    lines.extend(f'  | {j} => rows{j}[i%16]!' for j in range(len(chunks)))
    lines+=['  | _ => (0,0,0)','',
        f'def quickCross (x y : Nat) : Nat := (((row x).2.1 * (row y).2.2) / {2**(WIDTH*8)}) % {2**WIDTH}','']
    s=full[full.index('def policyOK'):full.index('def cross')].replace('ℕ','Nat').replace('bank.size',str(len(rows))).replace('(bank[k]!).1','(row k).1')
    lines.append(s)
    s=full[full.index('def leafOK'):full.index('set_option')].replace('ℕ','Nat').replace('* cross (','* quickCross (')
    lines.append(s)
    for j in range(n):
        a=full.index(f'def weights_{j} :')
        b=full.find(f'def weights_{j+1} :',a) if j+1<343 else full.index('end W160NinePacket',a)
        lines.append(full[a:b].replace('ℕ','Nat').rstrip())
    lines+=['',f'#print axioms leaf_{n-1}','end W160FastPacket','']
    return '\n'.join(lines)
if __name__=='__main__':(P/'FastNumeric.lean').write_text(emit(int(sys.argv[1]) if len(sys.argv)>1 else 343))
