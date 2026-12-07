module
prelude
public import ListTripleBridge
public import Init.Data.List.Range
public import Init.Data.List.Nat.Range
public import Init.Data.List.Pairwise
public import Init.ByCases

@[expose] public section
namespace Erdos41.ForwardGapIncidences
open ListTripleBridge

/-- The anchor and the two ordered endpoints of its forward gap. -/
structure Incidence where
  anchor : Nat
  low : Nat
  high : Nat
  deriving DecidableEq

def label (r : Incidence) : Nat := r.high-(r.anchor+r.low)

def Valid (P : Nat → Prop) (r : Incidence) : Prop :=
  P r.anchor ∧ P r.low ∧ P r.high ∧ r.anchor+r.low<r.high

private def orientation (r : Incidence) : Nat := if r.anchor≤r.low then 0 else 1

private theorem support {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀t,t∈[a,b,c] → P t := by
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> assumption

private theorem injective {P : Nat → Prop} (B : Unique P) (r s : Incidence)
    (vr : Valid P r) (vs : Valid P s) (eq : label r=label s)
    (eo : orientation r=orientation s) : r=s := by
  obtain ⟨a,c,b⟩ := r
  obtain ⟨u,v,w⟩ := s
  change P a ∧ P c ∧ P b ∧ a+c<b at vr
  change P u ∧ P v ∧ P w ∧ u+v<w at vs
  rcases vr with ⟨ha,hc,hb,hr⟩
  rcases vs with ⟨hu,hv,hw,hs⟩
  change b-(a+c)=w-(u+v) at eq
  change (if a≤c then 0 else 1 : Nat)=(if u≤v then 0 else 1 : Nat) at eo
  have perm := B [w,a,c] [b,u,v] (support hw ha hc) (support hb hu hv)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have fromLeft := perm.mem_iff.mpr (show b∈[b,u,v] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at fromLeft
  have ew : w=b := by omega
  subst w
  have pair := perm.cons_inv
  have m1 := pair.mem_iff.mp (show a∈[a,c] from .head _)
  have m2 := pair.mem_iff.mpr (show u∈[u,v] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m1 m2
  have ea : a=u := by
    by_cases ac : a≤c
    · by_cases uv : u≤v
      · omega
      · simp only [if_pos ac,if_neg uv] at eo
        omega
    · by_cases uv : u≤v
      · simp only [if_neg ac,if_pos uv] at eo
        omega
      · omega
  have ec : c=v := by omega
  subst u
  subst v
  rfl

private def code (r : Incidence) : Nat := 2*(label r-1)+orientation r

private theorem bit (r : Incidence) : orientation r<2 := by
  by_cases h : r.anchor≤r.low <;> simp [orientation,h]

/-- The total number of forward incidences (a,d) with d a global
positive site gap and 0<d-a≤R is bounded by 2R, uniformly over any
finite subfamily and over the physical locations of all endpoints. -/
theorem ledger {P : Nat → Prop} (B : Unique P) (events : List Incidence)
    (R : Nat) (unique : events.Nodup) (valid : ∀r∈events,Valid P r)
    (limited : ∀r∈events,label r≤R) : events.length≤2*R := by
  have pos (r : Incidence) (hr : r∈events) : 0<label r := by
    have h := (valid r hr).2.2.2
    dsimp only [label]
    omega
  have nc : (events.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ unique
    intro r s hr hs ne same
    have br := bit r
    have bs := bit s
    have pr := pos r hr
    have ps := pos s hs
    change 2*(label r-1)+orientation r=2*(label s-1)+orientation s at same
    exact ne (injective B r s (valid r hr) (valid s hs) (by omega) (by omega))
  have cover : (events.map code) ⊆ List.range (2*R) := by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
    apply List.mem_range.mpr
    have p := pos r hr
    have b := bit r
    have le := limited r hr
    dsimp only [code]
    omega
  simpa only [List.length_map,List.length_range] using nc.length_le_of_subset cover

/-- Each interval of positive signed labels (q,q+R] has the same capacity,
even when its nonnegative starting point is arbitrarily large. -/
theorem translated {P : Nat → Prop} (B : Unique P) (events : List Incidence)
    (q R : Nat) (unique : events.Nodup) (valid : ∀r∈events,Valid P r)
    (limited : ∀r∈events,q<label r ∧ label r≤q+R) : events.length≤2*R := by
  let shifted (r : Incidence) := 2*(label r-q-1)+orientation r
  have nc : (events.map shifted).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ unique
    intro r s hr hs ne same
    have br := bit r
    have bs := bit s
    have pr := (limited r hr).1
    have ps := (limited s hs).1
    change 2*(label r-q-1)+orientation r=2*(label s-q-1)+orientation s at same
    exact ne (injective B r s (valid r hr) (valid s hs) (by omega) (by omega))
  have cover : events.map shifted ⊆ List.range (2*R) := by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
    apply List.mem_range.mpr
    have bound := limited r hr
    have b := bit r
    dsimp only [shifted]
    omega
  simpa only [List.length_map,List.length_range] using nc.length_le_of_subset cover

end Erdos41.ForwardGapIncidences
#print axioms Erdos41.ForwardGapIncidences.ledger
#print axioms Erdos41.ForwardGapIncidences.translated
