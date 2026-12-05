"""Build the exact retained lexicographic clauses for the primitive registered coloring variables."""
from hashlib import sha256
from pathlib import Path
import gzip,json,sys
Q=Path(__file__).resolve().parent
from lex import build,CERT
from central_search import formula,SPLIT

def data(mode):
 _,vars,geo,_=formula(SPLIT,int(mode[1]));raw,_=build(mode);cnf=[tuple(map(int,l.split()[:-1])) for l in raw.splitlines()[1:]];base=len(geo);sel=set()
 with gzip.open(Q/(mode+'-optimized.lrat.gz'),'rt') as f:
  for line in f:
   a=list(map(int,line.split()));ix=a.index(0)
   sel.update(j for j in a[ix+1:-1] if base<j<=len(cnf))
 rows=[];pairs=[];mx=max((i-1-base)//3 for i in sel)
 for n in range(mx+1):
  first=cnf[base+3*n];a,b= -first[-2]-1,first[-1]-1
  ta=vars[a];tb=vars[b];assert ta[0]==tb[0]=='color' and tb[1:]==tuple(15-x for x in ta[:0:-1])
  pairs.append(tuple(ta[1:]))
  for kind in range(3):
   id=base+3*n+kind+1
   if id not in sel:continue
   g=[] if n==0 else [-1040-n]
   expected=g+([-(a+1),b+1] if kind==0 else [a+1,b+1,1040+n+1] if kind==1 else [-(a+1),-(b+1),1040+n+1]);assert list(cnf[id-1])==expected
   rows.append((n,a,b,kind))
 return pairs,rows

def main(mode):
 ps,rs=data(mode);job=Q/('lex-'+mode);job.mkdir(exist_ok=True)
 src='''import LexModel
import PhysicalAtoms
namespace W386FixedLex
open W386Resolution W386Geometry W386LexClauses W386Symmetry W386LexModel W40Coloring W40Rules
abbrev Triple := Fin 16 × Fin 16 × Fin 16
structure Slot where
  n : Nat
  a : Nat
  b : Nat
  t : Nat
deriving Inhabited
def ps : List Triple := ['''+','.join('('+','.join(map(str,p))+')' for p in ps)+''']
def slots : Array Slot := #['''+','.join('⟨'+','.join(map(str,r))+'⟩' for r in rs)+''']
def slot (i : Nat) := slots.getD i default
def atTriple (s : Slot) := ps[s.n]?.getD (0,0,0)
def ls (i : Nat) := let s := slot i; row s.n s.a s.b s.t
def shape (i : Nat) :=
  let s := slot i
  let q := atTriple s
  decide (ps[s.n]? = some q ∧ s.a < 1040 ∧ s.b < 1040 ∧
    W386Physical.atom s.a = .inl q ∧ W386Physical.atom s.b = .inl (mirrored q))
theorem allShape : ((List.range '''+str(len(rs))+''').all shape) = true := by decide +kernel
noncomputable def assign (k : Coloring) := model (W386Physical.primitive k)
  (readings k ps) (readings (reflect k) ps)
theorem agree (k : Coloring) (j : Nat) (hj : j<1040) :
    assign k j ↔ W386Physical.primitive k j = true := by simp [assign,model,hj]
theorem sat_row {k : Coloring} (hc : LexOK (readings k ps) (readings (reflect k) ps) = true)
    (i : Nat) (hi : i<'''+str(len(rs))+''') : Sat (assign k) (maskOf (ls i)) := by
  obtain ⟨entry,smallA,smallB,colorA,colorB⟩ := of_decide_eq_true
    (List.all_eq_true.mp allShape i (List.mem_range.mpr hi))
  exact lexical W386Physical.atom k ps hc _ _ _ _ _ entry smallA smallB colorA colorB
theorem canonical {h : Coloring} (he : ChildCounterexample '''+('true' if mode.startswith('H3') else 'false')+''' h) :
    ∃ k : Coloring, ChildCounterexample '''+('true' if mode.startswith('H3') else 'false')+''' k ∧
      (∀ j, j<1040 → (assign k j ↔ W386Physical.primitive k j=true)) ∧
      ∀ i, i<'''+str(len(rs))+''' → Sat (assign k) (maskOf (ls i)) := by
  obtain ⟨k,child,hlex⟩ := child_representative _ ps he
  exact ⟨k,child,agree k,sat_row hlex⟩
end W386FixedLex
#print axioms W386FixedLex.canonical
'''
 p=job/'FixedLex.lean';p.write_text(src);rec={'mode':mode,'pairs':len(ps),'used_lexical':len(rs),'bytes':len(src.encode()),'sha256':sha256(src.encode()).hexdigest()}
 (job/'manifest.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True)
if __name__=='__main__':main(sys.argv[1])

