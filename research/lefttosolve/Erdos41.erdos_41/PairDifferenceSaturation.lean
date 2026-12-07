module
prelude
public import FrontierBitset

@[expose] public section
namespace Erdos41.PairDifferenceSaturation
open FrontierBitset

/-- All nonnegative signed differences of two unordered pair sums, allowing
repeated or shared old sites. -/
def mask (row : List Nat) : Nat :=
  rightShiftUnion (rightShiftUnion (leftShiftUnion (leftShiftUnion 1 row) row) row) row

theorem witness (row : List Nat) (d : Nat) (setBit : (mask row).testBit d=true) :
    ∃ a∈row, ∃ b∈row, ∃ c∈row, ∃ e∈row, d+a+b=c+e := by
  obtain ⟨a,ha,h₁⟩ := right_witness _ row d setBit
  obtain ⟨b,hb,h₂⟩ := right_witness _ row (a+d) h₁
  obtain ⟨c,hc,j,h₃,h₄⟩ := left_witness _ row (b+(a+d)) h₂
  obtain ⟨e,he,t,h₅,h₆⟩ := left_witness 1 row j h₃
  have zero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h₅
  exact ⟨a,ha,b,hb,c,hc,e,he,by omega⟩

theorem fresh_gap {P : Nat → Prop} (B : PrefixTransplant.B3 P)
    (row : List Nat) (sub : ∀ a∈row, P a) {n u v : Nat}
    (maskFull : mask row % 2^n = 2^n-1)
    (hu : P u) (hv : P v) (fresh : u∉row ∨ v∉row) (order : u<v) :
    n ≤ v-u := by
  rcases Nat.lt_or_ge (v-u) n with short | enough
  · have hb := congrArg (fun s : Nat => s.testBit (v-u)) maskFull
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, short,
      decide_true, Bool.true_and] at hb
    obtain ⟨a,ha,b,hb',c,hc,e,he,eq⟩ := witness row (v-u) hb
    have supported (x y z : Nat) (hx : P x) (hy : P y) (hz : P z) :
        PrefixTransplant.Supported P [x,y,z] := by
      intro a mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> assumption
    have perm := B [v,a,b] [u,c,e] (supported _ _ _ hv (sub _ ha) (sub _ hb'))
      (supported _ _ _ hu (sub _ hc) (sub _ he)) rfl rfl (by
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
        omega)
    rcases fresh with fu | fv
    · have m := perm.mem_iff.mpr (show u∈[u,c,e] from .head _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with bad | rfl | rfl
      · omega
      · exact False.elim (fu ha)
      · exact False.elim (fu hb')
    · have m := perm.mem_iff.mp (show v∈[v,a,b] from .head _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with bad | rfl | rfl
      · omega
      · exact False.elim (fv hc)
      · exact False.elim (fv he)
  · exact enough

end Erdos41.PairDifferenceSaturation
#print axioms Erdos41.PairDifferenceSaturation.witness
#print axioms Erdos41.PairDifferenceSaturation.fresh_gap
