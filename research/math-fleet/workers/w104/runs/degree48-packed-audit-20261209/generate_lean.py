"""Generate exact packed witness shard from archived packed48.csv.
Uncompiled; needs pinned original PackedWitness imports.
python generate_lean.py 0 64 Degree48Witness000.lean
"""
import csv,sys,itertools
from pathlib import Path
start,end=map(int,sys.argv[1:3]);assert 0<=start<end<=64511
rows=list(itertools.islice(csv.reader(open('packed48.csv')),start,end));assert len(rows)==end-start
ns=f'MathFleet.W104.Degree48Packed{start}'
lines=['import PackedWitness','',f'namespace {ns}','open OMA.S_oeis_a401119 MathFleet.W104.PackedWitness MathFleet.W23.A401119','set_option maxRecDepth 50000','set_option maxHeartbeats 100000000','','def invAt (pairs : List (Nat × Nat)) (x : Nat) : Nat :=','  ((pairs.find? (fun p => p.1 == x)).map Prod.snd).getD 0','',f'theorem model48 : packedPow 48 {0x17d1219b6f6eb} 2 49 (2^48) = 2 := by decide +kernel','']
for j,r in enumerate(rows,start):
 d,y,a,b,c,*iv=map(int,r);pts=[a,a^1,b,b^1,c,c^1];invs=','.join(f'({x},{z})' for x,z in zip(iv[::2],iv[1::2]))
 lines += [f'def points{j} : List Nat := {pts}',f'def inverse{j} : Nat → Nat := invAt [{invs}]',f'theorem witness{j} : 6 ≤ diffUnif 48 {d} := by',f'  have h : points{j}.toFinset.card = 6 := by decide +kernel','  rw [← h]',f'  exact canonical_lower_bound 48 {0x17d1219b6f6eb} 48 {d} {y} points{j} inverse{j}','    (by decide) (by decide) model48 (by decide +kernel)',f'#print axioms witness{j}','']
lines += [f'end {ns}'];Path(sys.argv[3]).write_text('\n'.join(lines)+'\n')
