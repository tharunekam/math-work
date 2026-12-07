module
prelude
public import SuffixPareto
public import FrontierForbiddenCount
public import Init.ByCases

@[expose] public section
namespace Erdos41.ParetoExchange
open SuffixPareto

/-- Insert a site at its position in a decreasing suffix. -/
def splice (y : Nat) : List Nat → List Nat
  | [] => [y]
  | a::s => if a<y then y::a::s else a::splice y s

theorem mem_splice (y z : Nat) (s : List Nat) :
    z∈splice y s ↔ z=y ∨ z∈s := by
  induction s with
  | nil => simp [splice]
  | cons a s ih =>
    by_cases h : a<y
    · simp only [splice,if_pos h,List.mem_cons]
    · simp only [splice,if_neg h,List.mem_cons,ih]
      exact or_left_comm

theorem ordered {y : Nat} (s : List Nat) (inc : s.Pairwise (· > ·)) (fresh : y∉s) :
    (splice y s).Pairwise (· > ·) := by
  induction s with
  | nil => simp [splice]
  | cons a s ih =>
    obtain ⟨down,tailOrder⟩ := List.pairwise_cons.mp inc
    by_cases h : a<y
    · rw [splice,if_pos h]
      apply List.pairwise_cons.mpr
      refine ⟨?_,inc⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|old
      · exact h
      · exact Nat.lt_trans (down z old) h
    · rw [splice,if_neg h]
      have ne : y≠a := fun e => fresh (List.mem_cons.mpr (Or.inl e))
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tailOrder (fun hy => fresh (List.mem_cons_of_mem a hy))⟩
      intro z hz
      rcases (mem_splice y z s).mp hz with rfl|old
      · omega
      · exact down z old

theorem below (s : List Nat) (y x : Nat) (yx : y≤x)
    (inc : (x::s).Pairwise (· > ·)) : Below (splice y s) (x::s) := by
  induction s generalizing x with
  | nil => exact ⟨yx,True.intro⟩
  | cons a s ih =>
    obtain ⟨down,tailOrder⟩ := List.pairwise_cons.mp inc
    by_cases h : a<y
    · rw [splice,if_pos h]
      exact ⟨yx,SuffixPareto.refl (a::s)⟩
    · rw [splice,if_neg h]
      exact ⟨Nat.le_of_lt (down a List.mem_cons_self),ih a (by omega) tailOrder⟩

/-- Sorted replacement of the largest unfixed site shows that this site is
the least legal fresh insertion anywhere above the fixed base. -/
theorem head_least (base t : List Nat) (x y : Nat) (m : Minimal base (x::t))
    (aboveBase : ∀z∈base,z<y) (fresh : y∉t++base)
    (legal : PrefixTransplant.B3 (fun z => z∈y::(t++base))) : x≤y := by
  by_cases hxy : x≤y
  · exact hxy
  · have big : (x::(t++base)).Pairwise (· > ·) := m.1.1
    obtain ⟨all,rest⟩ := List.pairwise_cons.mp big
    obtain ⟨tOrd,bOrd,cross⟩ := List.pairwise_append.mp rest
    have lo : (x::t).Pairwise (· > ·) :=
      List.pairwise_cons.mpr ⟨fun z hz => all z (List.mem_append.mpr (Or.inl hz)),tOrd⟩
    have clean : y∉t := fun hit => fresh (List.mem_append.mpr (Or.inl hit))
    have newOrd : (splice y t++base).Pairwise (· > ·) := by
      apply List.pairwise_append.mpr
      refine ⟨ordered t tOrd clean,bOrd,?_⟩
      intro z hz q hq
      rcases (mem_splice y z t).mp hz with rfl|old
      · exact aboveBase q hq
      · exact cross z old q hq
    have sub : ∀z∈splice y t++base,z∈y::(t++base) := by
      intro z hz
      rcases List.mem_append.mp hz with h|old
      · rcases (mem_splice y z t).mp h with rfl|member
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem y (List.mem_append.mpr (Or.inl member))
      · exact List.mem_cons_of_mem y (List.mem_append.mpr (Or.inr old))
    have ok : Valid base (splice y t) := by
      refine ⟨newOrd,?_⟩
      intro u v su sv lu lv eq
      exact legal u v (fun z hz => sub z (su z hz)) (fun z hz => sub z (sv z hz)) lu lv eq
    have same := m.2 (splice y t) ok (below t y x (by omega) lo)
    have inNew : x∈splice y t := by rw [same]; exact List.mem_cons_self
    rcases (mem_splice y x t).mp inNew with eq|old
    · omega
    · have lt := all x (List.mem_append.mpr (Or.inl old))
      omega

/-- This absolute quintic bound applies to every Pareto-minimal normalized
row, including ones with a nonminimal previous suffix. -/
theorem quintic (t : List Nat) (x : Nat) (m : Minimal [0] (x::t)) :
    x≤FrontierForbiddenCount.polynomial (t.length+1) := by
  have v := tail m.1
  have zero : 0∈t++[0] := List.mem_append.mpr (Or.inr List.mem_cons_self)
  obtain ⟨y,bound,fresh,legal⟩ := FrontierForbiddenCount.fresh_le zero v.2
  have ne : y≠0 := fun eq => fresh (eq.symm ▸ zero)
  have xy := head_least [0] t x y m (by intro z hz; simp at hz; omega) fresh legal
  have cap : y≤FrontierForbiddenCount.polynomial (t.length+1) := by simpa using bound
  exact Nat.le_trans xy cap

end Erdos41.ParetoExchange
#print axioms Erdos41.ParetoExchange.head_least
#print axioms Erdos41.ParetoExchange.quintic
