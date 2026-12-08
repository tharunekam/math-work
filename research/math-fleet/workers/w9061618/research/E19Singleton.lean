import E19Incidence
import Init.Data.Nat.Bitwise.Lemmas

namespace E19Singleton

def sites (mask : Nat) := (List.range 12).filter (fun v => mask.testBit v)

private theorem valid_site {m : Nat} (small : m < 4096) (v : Nat) :
    v ∈ sites m ↔ m.testBit v = true := by
  rw [sites,List.mem_filter]
  constructor
  · exact And.right
  · intro bit
    refine ⟨List.mem_range.mpr ?_,bit⟩
    apply Nat.lt_of_not_ge
    intro le
    have upper : m < 2^v := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right Nat.zero_lt_two le)
    rw [Nat.testBit_lt_two_pow upper] at bit
    contradiction

/-- Exhaustive first census layer. Every admissible first block is equivalent
to precisely the prefix mask of its own size under a hole-fixing permutation. -/
theorem classify (m : Nat) (small : m < 4096) :
    let n := (sites m).length
    ∃ f g : Nat → Nat, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      (∀ x, 12 ≤ x → f x = x) ∧
      (∀ x, m.testBit x = (2^n-1).testBit (f x)) := by
  classical
  let s := sites m
  let n := s.length
  let t := List.range n
  have nd : s.Nodup := List.nodup_range.sublist (List.filter_sublist)
  have len : s.length = t.length := by simp [t,n]
  obtain ⟨f,g,gf,fg,onto,fix⟩ := E19Incidence.align_fresh s t nd List.nodup_range len
  have limit : n ≤ 12 := by
    exact Nat.le_trans (List.filter_sublist (p := fun v => m.testBit v) (l := List.range 12)).length_le (Nat.le_of_eq (List.length_range (n := 12)))
  refine ⟨f,g,gf,fg,?_,?_⟩
  · intro x high
    apply fix
    · exact fun h => Nat.not_lt_of_ge high (List.mem_range.mp (List.mem_filter.mp h).1)
    · exact fun h => Nat.not_lt_of_ge (Nat.le_trans limit high) (List.mem_range.mp h)
  · intro x
    have transported : x ∈ s ↔ f x ∈ t := by
      rw [←onto]
      constructor
      · exact List.mem_map_of_mem
      · intro belongs
        obtain ⟨y,hy,e⟩ := List.mem_map.mp belongs
        have yx := (gf y).symm.trans ((congrArg g e).trans (gf x))
        exact yx ▸ hy
    rw [Nat.testBit_two_pow_sub_one]
    apply Bool.eq_iff_iff.mpr
    exact (valid_site small x).symm.trans (transported.trans (by simp [t,n,s]))

end E19Singleton
#print axioms E19Singleton.classify
