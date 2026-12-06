import W51WallDiagonalEntropy
import W51WallUniformTwins

/-! For a fixed wall, any Boolean restriction on the past observation
histories may be imposed. All but an explicit sub-binary list of eligible
histories have another eligible history whose inverse agrees outside
the first k cells, for every possible terminal row. -/
namespace W51.WallHistoryTwins

open W51.ForcedHalf W51.WallCascade W51.WallCascadePhysical W51.WallFullFibre
open W51.WallDiagonal W51.WallDiagonalPhysical W51.WallDiagonalEntropy W51.WallUniformTwins

def label (w : Nat → Bool) (k b : Nat) := diagonal k (layout w b.testBit k)
def pool (ok : Nat → Bool) (k : Nat) := (List.range (2^k)).filter ok

def pick (w ok : Nat → Bool) (k : Nat) (q : List Pair) :=
  ((pool ok k).find? (fun b => decide (label w k b=q))).getD 0

def exceptions (w ok : Nat → Bool) (n : Nat) := (cover n).map (pick w ok (8+n))

theorem small (w ok : Nat → Bool) (n : Nat) :
    (exceptions w ok n).length*32^n≤428552*63^n := by
  rw [exceptions,List.length_map]
  exact upper n

private theorem size_layout (w b : Nat → Bool) (k : Nat) : (layout w b k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [layout,List.length_cons,ih]

theorem represented (w ok : Nat → Bool) (n b : Nat) (bound : b<2^(8+n)) (eligible : ok b=true)
    : ∃ c, c∈exceptions w ok n ∧ c<2^(8+n) ∧ ok c=true ∧ label w (8+n) c=label w (8+n) b := by
  let k := 8+n
  let q := label w k b
  have bank : q∈cover n := complete n (layout w b.testBit k) (size_layout _ _ _)
  have inPool : b∈pool ok k := List.mem_filter.mpr ⟨List.mem_range.mpr bound,eligible⟩
  let test := fun c => decide (label w k c=q)
  cases found : (pool ok k).find? test with
  | none =>
    have absent := List.find?_eq_none.mp found b inPool
    exact False.elim (absent (by change decide (q=q)=true; simp))
  | some c =>
    have inc := List.mem_of_find?_eq_some found
    obtain ⟨range,good⟩ := List.mem_filter.mp inc
    have same := of_decide_eq_true (List.find?_some found)
    have chosen : pick w ok k q=c := by
      change ((pool ok k).find? test).getD 0=c
      rw [found] <;> rfl
    exact ⟨c,List.mem_map.mpr ⟨q,bank,chosen⟩,List.mem_range.mp range,good,same⟩

theorem partner (w ok : Nat → Bool) (n b : Nat) (bound : b<2^(8+n)) (eligible : ok b=true)
    (outside : b∉exceptions w ok n) :
    ∃ c, c<2^(8+n) ∧ ok c=true ∧ c≠b ∧ label w (8+n) c=label w (8+n) b := by
  obtain ⟨c,inside,size,good,same⟩ := represented w ok n b bound eligible
  exact ⟨c,size,good,fun eq => outside (eq ▸ inside),same⟩

private theorem different_bit (k a b : Nat) (ha : a<2^k) (hb : b<2^k) (diff : a≠b) :
    ∃ t, t<k ∧ a.testBit t≠b.testBit t := by
  classical
  apply Classical.byContradiction
  intro absent
  apply diff
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases lo : j<k
  · exact Classical.byContradiction (fun ne => absent ⟨j,lo,ne⟩)
  · have clear (x : Nat) (small : x<2^k) : x.testBit j=false := by
      have h := Nat.testBit_mod_two_pow x k j
      rw [Nat.mod_eq_of_lt small] at h
      simpa [lo] using h
    exact (clear a ha).trans (clear b hb).symm

def FiniteRow (u : Nat → Bool) := ∃ M, ∀ j, M≤j → u j=false

private theorem transfer (u v : Nat → Bool) (k : Nat) (tail : ∀ j, k≤j → u j=v j) :
    FiniteRow u → FiniteRow v := by
  rintro ⟨M,clear⟩
  exact ⟨k+M,fun j hj => (tail j (by omega)).symm.trans (clear j (by omega))⟩

theorem uniform_partner (w ok : Nat → Bool) (n b : Nat) (bound : b<2^(8+n)) (eligible : ok b=true)
    (outside : b∉exceptions w ok n) :
    ∃ c, c<2^(8+n) ∧ ok c=true ∧ c≠b ∧ ∀ y : Nat → Bool,
      let k := 8+n
      let u := lift w b.testBit k y
      let v := lift w c.testBit k y
      u≠v ∧ (FiniteRow u ↔ FiniteRow v) ∧ simulate w u k=y ∧ simulate w v k=y ∧
      ∀ t j, t<k → k≤j → simulate w u t j=simulate w v t j := by
  obtain ⟨c,bc,ec,ne,classes⟩ := partner w ok n b bound eligible outside
  refine ⟨c,bc,ec,ne,?_⟩
  intro y
  let k := 8+n
  let u := lift w b.testBit k y
  let v := lift w c.testBit k y
  have a := lift_spec w b.testBit k y
  have d := lift_spec w c.testBit k y
  obtain ⟨i,hi,diff⟩ := different_bit k b c bound bc (Ne.symm ne)
  have rays (t j : Nat) (ht : t<k) (hj : k≤j) : simulate w u t j=simulate w v t j := by
    apply same_rays (simulate_evolves w u) (simulate_evolves w v) k (a.1.trans d.1.symm) _ t j ht hj
    rw [lift_boundary,lift_boundary]
    exact classes.symm
  have tail (j : Nat) (hj : k≤j) : u j=v j := rays 0 j (by dsimp only [k]; omega) hj
  exact ⟨distinct w b.testBit c.testBit k y i hi diff,
    ⟨transfer u v k tail,transfer v u k (fun j hj => (tail j hj).symm)⟩,a.1,d.1,rays⟩

#print axioms small
#print axioms represented
#print axioms partner
#print axioms uniform_partner
end W51.WallHistoryTwins
