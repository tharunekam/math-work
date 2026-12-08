import ThreeSpokeConditions
import ThreeSpokeSign

namespace Erdos132.ThreeSpokeScreen
open Finset Erdos132.ThreeSpokeProfiles Erdos132.ThreeSpokePolynomial

def codes : List Code := do
  let a ← List.finRange 3
  let b ← List.finRange 3
  let c ← List.finRange 3
  return (a,b,c)

@[simp] theorem mem_codes (p : Code) : p∈codes := by
  obtain ⟨a,b,c⟩ := p
  simp [codes]

def triangle (L : List Code) (R : Code→Code→Bool) : Bool :=
  L.any fun p => L.any fun q => L.any fun r =>
    decide (p≠q ∧ p≠r ∧ q≠r) && (R p q && (R p r && R q r))

theorem triangle_true {L : List Code} (R : Code→Code→Bool) (p q r : Code)
    (hp : p∈L) (hq : q∈L) (hr : r∈L) (ne : p≠q ∧ p≠r ∧ q≠r)
    (pairs : R p q=true ∧ R p r=true ∧ R q r=true) : triangle L R=true := by
  exact List.any_eq_true.mpr ⟨p,hp,List.any_eq_true.mpr ⟨q,hq,List.any_eq_true.mpr
    ⟨r,hr,Bool.and_eq_true.mpr ⟨decide_eq_true ne,Bool.and_eq_true.mpr
      ⟨pairs.1,Bool.and_eq_true.mpr pairs.2⟩⟩⟩⟩⟩

def weak (i j : Code) (valid : Code→Bool) (edge cross : Code→Code→Bool) : Bool :=
  let pool := codes.filter valid
  let common := pool.filter (fun p => decide (p≠i ∧ p≠j) && (edge i p && edge j p))
  valid i && (valid j && (decide (4≤common.length) && (triangle common edge && triangle pool cross)))

theorem weak_true {i j : Code} (valid : Code→Bool) (edge cross : Code→Code→Bool)
    (input : Necessary i j (fun q=>valid q=true) (fun x y=>edge x y=true)
      (fun x y=>cross x y=true)) : weak i j valid edge cross=true := by
  classical
  let L := codes.filter valid
  let M := L.filter (fun p => decide (p≠i ∧ p≠j) && (edge i p && edge j p))
  have memL (p : Code) (hp : valid p=true) : p∈L := List.mem_filter.mpr ⟨mem_codes p,hp⟩
  obtain ⟨C,cs,sites,p,hp,q,hq,r,hr,ne,ne',ne'',pq,pr,qr⟩ := input.common
  have inside {w : Code} (hw : w∈C) : w∈M := by
    obtain ⟨yes,ni,nj,ei,ej⟩ := sites w hw
    exact List.mem_filter.mpr ⟨memL w yes,Bool.and_eq_true.mpr
      ⟨decide_eq_true ⟨ni,nj⟩,Bool.and_eq_true.mpr ⟨ei,ej⟩⟩⟩
  have subset : C⊆M.toFinset := fun _ hp => List.mem_toFinset.mpr (inside hp)
  have size := cs.trans ((card_le_card subset).trans (List.toFinset_card_le M))
  have tri := triangle_true edge p q r (inside hp) (inside hq) (inside hr) ⟨ne,ne',ne''⟩
    ⟨pq,pr,qr⟩
  obtain ⟨s,t,u,hs,ht,hu,st,su,tu,e₁,e₂,e₃⟩ := input.external
  have ext := triangle_true cross s t u (memL s hs) (memL t ht) (memL u hu) ⟨st,su,tu⟩
    ⟨e₁,e₂,e₃⟩
  exact Bool.and_eq_true.mpr ⟨input.first,Bool.and_eq_true.mpr ⟨input.second,
    Bool.and_eq_true.mpr ⟨decide_eq_true size,Bool.and_eq_true.mpr ⟨tri,ext⟩⟩⟩⟩

theorem necessary_weaken {i j : Code} {eligible eligible' : Code→Prop}
    {edge cross edge' cross' : Code→Code→Prop} (h : Necessary i j eligible edge cross)
    (vv : ∀p,eligible p→eligible' p) (ee : ∀p q,edge p q→edge' p q)
    (cc : ∀p q,cross p q→cross' p q) : Necessary i j eligible' edge' cross' := by
  refine ⟨vv _ h.first,vv _ h.second,?_,?_⟩
  · obtain ⟨C,sz,inp,p,hp,q,hq,r,hr,pq,pr,qr,e₁,e₂,e₃⟩ := h.common
    refine ⟨C,sz,?_,p,hp,q,hq,r,hr,pq,pr,qr,ee _ _ e₁,ee _ _ e₂,ee _ _ e₃⟩
    intro w hw
    obtain ⟨v,wi,wj,l,r⟩ := inp _ hw
    exact ⟨vv _ v,wi,wj,ee _ _ l,ee _ _ r⟩
  · obtain ⟨p,q,r,hp,hq,hr,pq,pr,qr,e₁,e₂,e₃⟩ := h.external
    exact ⟨p,q,r,vv _ hp,vv _ hq,vv _ hr,pq,pr,qr,cc _ _ e₁,cc _ _ e₂,cc _ _ e₃⟩

/-- An overapproximation to real zeros over a currently active seed factor. -/
def could (f : Tape) (p : E) : Bool := !(excludes 24 f (compile p))

theorem zero_could {f : Tape} {p : E} {t : ℝ} (hf : value t f=0) (hp : p.atReal t=0) :
    could f p=true := by
  have h := excludes_sound 24 f (compile p) hf ((value_compile t p).trans hp)
  simp [could,h]

#print axioms weak_true
#print axioms necessary_weaken
#print axioms zero_could
end Erdos132.ThreeSpokeScreen
