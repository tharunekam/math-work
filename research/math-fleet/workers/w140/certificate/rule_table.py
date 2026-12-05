"""Reconstruct W140 base clauses directly from selected original geometric rule IDs."""
from math import comb
from pathlib import Path
from itertools import combinations
import sys
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parents[1]/'geometry-h1'))
from render import ar,table
from audit_pool_source import original
from reslice import reslice

RULES='''
def originalBase (i : Nat) : Nat :=
  let mask := baseMaskRead (i / PAGE)
  let remain := (List.range (i % PAGE)).foldl (fun m _ => m &&& (m-1)) mask
  (baseOff.getD (i / PAGE) 0) + (remain - (remain &&& (remain-1))).log2

def chooseSmall (n k : Nat) := binomials.getD (7*n+k) 0
/-- Lexicographic unranking, with each selected point in a four-bit field. -/
def comboWord : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | rem+1, lo, k, rank =>
    if k = 0 then 0 else
    let first := chooseSmall rem (k-1)
    if rank < first then lo + 16 * comboWord rem (lo+1) (k-1) rank
    else comboWord rem (lo+1) k (rank-first)
def vertex (word k : Nat) : Fin 16 := ⟨(word >>> (4*k)) % 16, Nat.mod_lt _ (by decide)⟩
def pointValue (v : Nat) : Fin 16 := ⟨v % 16, Nat.mod_lt _ (by decide)⟩
def endpointBlock (q : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f+1, lo, hi =>
    if hi ≤ lo+1 then lo else
    let m := (lo+hi)/2
    if pairStarts.getD m 0 ≤ q then endpointBlock q f m hi else endpointBlock q f lo m

def decodeRule (j : Nat) : W40Rules.Rule := Id.run do
  if j < 14560 then
    let w := comboWord 16 0 4 (j / 8)
    return .packet (vertex w 0) (vertex w 1) (vertex w 2) (vertex w 3)
      ⟨(j / 2) % 4, Nat.mod_lt _ (by decide)⟩ (decide (j % 2 = 1))
  if j < 18928 then
    let w := comboWord 16 0 5 (j-14560)
    return .noTrue5 (vertex w 0) (vertex w 1) (vertex w 2) (vertex w 3) (vertex w 4)
  if j < 26936 then
    let w := comboWord 16 0 6 (j-18928)
    return .noFalse6 (vertex w 0) (vertex w 1) (vertex w 2) (vertex w 3) (vertex w 4) (vertex w 5)
  if 35744 ≤ j then
    let u := ruleUnits.getD (j-35744) 0
    return .unit (vertex u 0) (vertex u 1) (vertex u 2) (decide (4096 ≤ u))
  let block := endpointBlock j 8 0 120
  let pair := packedPair.getD block 0
  let av := pair % 16
  let bv := pair / 16
  let a := pointValue av
  let b := pointValue bv
  let t := j - pairStarts.getD block 0
  let n := bv-av-1
  if t = 0 then return .joined44 a b
  if t = 1 then return .joined35 a b
  if t < 2+n then return .end3True a (pointValue (av+1+(t-2))) b
  let q := t-2-n
  let cut := 2 * chooseSmall n 2
  if q < cut then
    let w := comboWord n (av+1) 2 (q/2)
    if q % 2 = 0 then return .end4True a (vertex w 0) (vertex w 1) b
    else return .end4False a (vertex w 0) (vertex w 1) b
  let w := comboWord n (av+1) 3 (q-cut)
  return .end5False a (vertex w 0) (vertex w 1) (vertex w 2) b

def originalAtom : W40Atoms.Atom → Nat
  | .inl (a,b,c) => 560 - chooseSmall (16-a.val) 3 +
      (chooseSmall (15-a.val) 2 - chooseSmall (16-b.val) 2) + (c.val-b.val-1)
  | .inr (tag,a,b) => 560+120*(tag.val-1)+(120-chooseSmall (16-a.val) 2)+(b.val-a.val-1)
def denseAtom (a : W40Atoms.Atom) : Nat :=
  let k := originalAtom a
  ((denseGroups.getD (k / 32) 0) >>> (10*(k % 32))) % 1024
def baseList (i : Nat) : List Nat :=
  (decodeRule (originalBase i)).clause.map fun l => 2*denseAtom l.1 + (if l.2 then 1 else 0)
'''
def generate(layout,certificate,cnf,out):
 ids,clauses,r,b=original(cnf,certificate)
 selected=[x-1 for x in ids[:b]];page=32
 offs=[];masks=[]
 for k in range(0,b,page):
  rr=selected[k:k+page];offs.append(rr[0]);masks.append(sum(1<<(i-rr[0]) for i in rr))
 pairs=list(combinations(range(16),2));vv=26936;bound=[]
 for a,bb in pairs:
  bound.append(vv);m=bb-a-1
  vv+=2+m+2*comb(m,2)+comb(m,3)
 assert vv==35744
 dense={u:i for i,u in enumerate(sorted({abs(x) for row in clauses for x in row}))}
 denseWords=[sum(dense.get(i+j+1,0)<<(10*j) for j in range(32)) for i in range(0,1040,32)]
 triples=list(combinations(range(16),3)); units=[]
 for line in cnf.read_text().splitlines()[-7:]:
  lit,zero=map(int,line.split());assert zero==0
  a,b,c=triples[abs(lit)-1];units.append(a+16*b+256*c+4096*(lit>0))
 prefix=table('baseMask',masks,64)+[ar('baseOff',offs),ar('binomials',[comb(i,j) for i in range(17) for j in range(7)]),ar('pairStarts',bound),ar('packedPair',[a+16*b for a,b in pairs]),ar('ruleUnits',units),ar('denseGroups',denseWords)]
 source=layout.read_text();a=source.index('def cells0 :');e=source.index('def learned0 :',a)
 source=source[:a]+'\n'.join(prefix)+'\n'+RULES.replace('PAGE',str(page))+source[e:]
 out.write_text(source)
 print('before',layout.stat().st_size,'after',out.stat().st_size,'base rows',b,'bits',sum(x.bit_length() for x in masks))
if __name__=='__main__':generate(*map(Path,sys.argv[1:5]))
