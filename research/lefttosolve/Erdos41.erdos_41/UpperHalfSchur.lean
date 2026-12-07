module
prelude
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos41.UpperHalfSchur
open scoped BigOperators

/-- The possible first summands of an ordered representation of c with a
strictly positive second summand in S. -/
def fiber (S : Finset Nat) (c : Nat) : Finset Nat :=
  S.filter (fun x => x<c ∧ c-x∈S)

def count (r : Nat) (S : Finset Nat) : Nat :=
  ∑ c ∈ S,if r<c then (fiber S c).card else 0

private theorem fiber_mono {S T : Finset Nat} (st : S⊆T) (c : Nat) :
    fiber S c⊆fiber T c := by
  intro x hx
  obtain ⟨own,lt,other⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨st own,lt,st other⟩

/-- Reflecting all sites strictly below c across c/2 gives the actual
ordered representation fiber. This loses at most the c−1 allowed places. -/
theorem reflect (S : Finset Nat) (c : Nat) (hc : c∈S)
    (range : ∀ x∈S,1≤x ∧ x≤c) :
    2*(S.card-1)≤(c-1)+(fiber S c).card := by
  let F := S.erase c
  let G := F.image (fun x => c-x)
  have side {x : Nat} (h : x∈F) : 1≤x ∧ x<c := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
    obtain ⟨pos,le⟩ := range x mem
    exact ⟨pos,lt_of_le_of_ne le ne⟩
  have injective : Set.InjOn (fun x => c-x) (F : Set Nat) := by
    intro x hx y hy eq
    have a := (side hx).2
    have b := (side hy).2
    omega
  have imageCard : G.card=F.card := Finset.card_image_of_injOn injective
  have outside : F∪G⊆Finset.Ico 1 c := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact Finset.mem_Ico.mpr (side h)
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p,l⟩ := side ha
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have inside : F∩G⊆fiber S c := by
    intro x hx
    obtain ⟨own,other⟩ := Finset.mem_inter.mp hx
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp other
    have ly := (side hy).2
    have recovers : c-x=y := by omega
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp own).2,(side own).2,
      recovers.symm ▸ (Finset.mem_erase.mp hy).2⟩
  have cap := Finset.card_le_card outside
  rw [Nat.card_Ico] at cap
  have both := Finset.card_le_card inside
  have sizes := Finset.card_union_add_card_inter F G
  have erased : F.card=S.card-1 := Finset.card_erase_of_mem hc
  omega

/-- s vacant terminal sites are retained in the induction. Removing the
maximum both drops the excess by one and creates one more vacant terminal
site, improving the usual e² lower bound. -/
theorem with_slack (r e : Nat) :
    ∀ (S : Finset Nat) (s : Nat),
      (∀ x∈S,1≤x ∧ x+s≤2*r) → S.card=r+e →
      3*e^2+2*s*e≤2*count r S+e := by
  induction e with
  | zero =>
    intro S s _ _
    simp
  | succ e ih =>
    intro S s contained card
    have nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
    let c := S.max' nonempty
    have hc : c∈S := S.max'_mem nonempty
    have biggest (x : Nat) (hx : x∈S) : x≤c := S.le_max' x hx
    let F := S.erase c
    have small : F.card=r+e := by
      dsimp [F]
      rw [Finset.card_erase_of_mem hc,card]
      omega
    have rest (x : Nat) (hx : x∈F) : 1≤x ∧ x+(s+1)≤2*r := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
      have le := biggest x mem
      have top := (contained c hc).2
      exact ⟨(contained x mem).1,by omega⟩
    have previous := ih F (s+1) rest small
    have all : S⊆Finset.Icc 1 c := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨(contained x hx).1,biggest x hx⟩
    have extent := Finset.card_le_card all
    rw [Nat.card_Icc] at extent
    have upper : r<c := by omega
    have reflected := reflect S c hc (fun x hx => ⟨(contained x hx).1,biggest x hx⟩)
    have htop := (contained c hc).2
    have contribution : 2*e+1+s≤(fiber S c).card := by omega
    let f (k : Nat) := if r<k then (fiber S k).card else 0
    have monotone : count r F≤∑ k ∈ F,f k := by
      apply Finset.sum_le_sum
      intro k _
      unfold f
      split
      · exact Finset.card_le_card (fiber_mono (Finset.erase_subset c S) k)
      · exact le_rfl
    have splitSum : (∑ k ∈ F,f k)+(fiber S c).card=count r S := by
      have h := Finset.sum_erase_add S f hc
      change (∑ k ∈ F,f k)+f c=count r S at h
      simpa only [f,if_pos upper] using h
    have numeric : 3*(e+1)^2+2*s*(e+1) =
        (3*e^2+2*(s+1)*e)+(4*e+2*s+3) := by ring
    change 3*(e+1)^2+2*s*(e+1)≤2*count r S+(e+1)
    rw [numeric]
    omega

/-- For any subset of [1,2r] of cardinal r+e there are at least
(3e²−e)/2 ordered Schur triples whose target is in its upper half. -/
theorem sharp (r e : Nat) (S : Finset Nat)
    (inside : ∀ x∈S,1≤x ∧ x≤2*r) (card : S.card=r+e) :
    3*e^2≤2*count r S+e := by
  simpa using with_slack r e S 0 (by simpa using inside) card

end Erdos41.UpperHalfSchur
#print axioms Erdos41.UpperHalfSchur.reflect
#print axioms Erdos41.UpperHalfSchur.with_slack
#print axioms Erdos41.UpperHalfSchur.sharp
