from itertools import product,combinations
from functools import cache
from random import Random
from pathlib import Path
import sys
from search import makeGroups,rays_for
from elimination import rowspace
dest=Path(sys.argv[1]);dest.mkdir(exist_ok=True,parents=True)
gs=makeGroups();Random(963).shuffle(gs)
states={};out=[]
def eq(h):
    def side(s):
        return '+'.join((('' if s*x==1 else str(s*x)+'*')+f'x {i}') for i,x in enumerate(h) if s*x>0) or '0'
    return side(1)+' = '+side(-1)
def visit(rows):
    R=rays_for(rows)
    assert all(any(r[j] for r in R) for j in range(7))
    if R in states:return states[R]
    H=rowspace(tuple(tuple(h[i]-(h[i+1] if i+1<7 else 0) for i in range(7)) for h in rows),7)
    n=len(states);states[R]=(n,H)
    @cache
    def sign(h):
        s=[sum(a*b for a,b in zip(h,r)) for r in R]
        return 0 if not any(s) else 1 if min(s)<0<max(s) else -1
    options=[(sum(sign(h)==1 for h in hs),J,hs) for J,hs in gs if all(sign(h)!=0 for h in hs)]
    _,J,hs=min(options,key=lambda k:k[0])
    lines=[f'private theorem state{n} (x : Fin 7 → ℤ) (order : Ordered x) (bad : EveryFourCollides x)'+''.join(f'\n    (h{i} : {eq(h)})' for i,h in enumerate(H))+' : False := by',
           '  have hit := bad '+' '.join(map(str,J))+' (by decide) (by decide) (by decide)',
           '  unfold FourCollision at hit',
           '  obtain ⟨p,ab,bc,cd,de,ef,fg⟩ := order',
           '  rcases hit with h | h | h | h | h | h']
    for h in hs:
        if sign(h)==-1:lines.append('  · omega')
        else:
            child,G=visit(rows+(h,))
            lines.append(f'  · exact state{child} x ⟨p,ab,bc,cd,de,ef,fg⟩ bad'+' (by omega)'*len(G))
    out.append('\n'.join(lines))
    return states[R]
visit(())
head='''module
public import Positive7Defs

@[expose] public section
namespace JSP801.PositiveSeven
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
'''
tail='''
theorem ordered_not_everyFourCollides (x : Fin 7 → ℤ) (order : Ordered x) :
    ¬ EveryFourCollides x := state0 x order

#print axioms ordered_not_everyFourCollides
end JSP801.PositiveSeven
'''
(dest/'Positive7Tree.lean').write_text(head+'\n\n'.join(out)+'\n'+tail)
print(len(states),'states')
qs=[]
for T in combinations(range(4),3):
    qs.append(tuple((i in T[:2])-(i in T[-1:]) for i in range(4)))
qs+= [(1,-1,-1,1),(1,1,1,-1)]
head='''module
public import Positive7Tree
public import Sextuple
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-! A new Lean certificate for Arévalo's prior seven-positive theorem. -/
@[expose] public section
namespace JSP801.PositiveSeven
open Finset
set_option maxHeartbeats 1000000

theorem four_coefficients {a b c d u v w s : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d)
    (free : ¬ FourCollision a b c d)
    (hu : u = -1 ∨ u = 0 ∨ u = 1) (hv : v = -1 ∨ v = 0 ∨ v = 1)
    (hw : w = -1 ∨ w = 0 ∨ w = 1) (hs : s = -1 ∨ s = 0 ∨ s = 1)
    (eq : u*a + v*b + w*c + s*d = 0) : u=0 ∧ v=0 ∧ w=0 ∧ s=0 := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
'''
parts=[]
for v in product((-1,0,1),repeat=4):
    ix=next((i for i,q in enumerate(qs) if v==q or tuple(-x for x in q)==v),None)
    if ix is None:parts.append('  · omega')
    else:
        term='(by omega)' if ix==5 else '(Or.inl (by omega))'
        term='(Or.inr '*ix+term+')'*ix
        parts.append('  · exact False.elim (free '+term+')')
tail='''
theorem independent_four {a b c d : ℤ} (p : 0<a) (ab : a<b) (bc : b<c) (cd : c<d)
    (free : ¬ FourCollision a b c d) : SignedIndependent ![a,b,c,d] := by
  intro z hz eq i
  have sum : z 0*a + z 1*b + z 2*c + z 3*d = 0 := by simpa [Fin.sum_univ_succ,add_assoc] using eq
  have h := four_coefficients p ab bc cd free (hz 0) (hz 1) (hz 2) (hz 3) sum
  fin_cases i <;> simp_all

theorem seven_positive {A : Finset ℤ} (card : A.card = 7) (positive : ∀ a ∈ A, 0<a) :
    ∃ B ⊆ A, B.card = 4 ∧ AddDissociated (B : Set ℤ) := by
  classical
  let x := A.orderEmbOfFin card
  have mem (i) : x i ∈ A := A.orderEmbOfFin_mem card i
  have ord : Ordered x := ⟨positive _ (mem 0),x.strictMono (by decide),x.strictMono (by decide),
    x.strictMono (by decide),x.strictMono (by decide),x.strictMono (by decide),x.strictMono (by decide)⟩
  by_contra fail
  apply ordered_not_everyFourCollides x ord
  intro i j k l ij jk kl
  by_contra free
  let f : Fin 4 → ℤ := ![x i,x j,x k,x l]
  have hf : SignedIndependent f := independent_four (positive _ (mem i))
    (x.strictMono ij) (x.strictMono jk) (x.strictMono kl) free
  obtain ⟨hd,hc⟩ := hf.dissociated_image
  apply fail
  refine ⟨univ.image f,?_,?_,hd⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    fin_cases z <;> simp [f] <;> apply mem
  · simpa only [Fintype.card_fin] using hc

theorem at_least_seven_positive {A : Finset ℤ} (card : 7 ≤ A.card) (positive : ∀ a ∈ A, 0<a) :
    ∃ B ⊆ A, B.card = 4 ∧ AddDissociated (B : Set ℤ) := by
  obtain ⟨C,sub,cC⟩ := Finset.exists_subset_card_eq card
  obtain ⟨B,hB,hc,hd⟩ := seven_positive cC fun a ha ↦ positive a (sub ha)
  exact ⟨B,hB.trans sub,hc,hd⟩

#print axioms seven_positive
#print axioms at_least_seven_positive
end JSP801.PositiveSeven
'''
(dest/'PositiveSeven.lean').write_text(head+'\n'.join(parts)+'\n'+tail)
