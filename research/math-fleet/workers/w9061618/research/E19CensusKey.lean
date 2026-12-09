import E19MaskKey
import Init.Data.List.Sort.Lemmas

namespace E19CensusKey
open E19MaskKey

def orderedKeys (ms : List Nat) :=
  ((List.range 12).map fun v => key v ms).mergeSort (· ≤ ·)

private theorem covered {ms : List Nat} (small : ∀ m ∈ ms, m < 4096)
    (i v : Nat) (h : entry ms i v = true) : v ∈ List.range 12 := by
  apply List.mem_range.mpr
  apply Nat.lt_of_not_ge
  intro high
  cases eq : ms[i]? with
  | none => simp [entry,eq] at h
  | some m =>
    have bound := small m (List.mem_of_getElem? eq)
    have power : 4096 ≤ 2^v := Nat.pow_le_pow_right Nat.zero_lt_two high
    have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound power)
    simp [entry,eq,zero] at h

/-- A direct positive checker for equivalence of two physically ordered lists
of blocks on the twelve occupied positions, lifted to the exact Fin 13 type. -/
theorem sound (left right : List Nat) (smallL : ∀ m ∈ left, m < 4096)
    (smallR : ∀ m ∈ right, m < 4096) (check : orderedKeys left = orderedKeys right) :
    ∃ f g : Fin 13 → Fin 13, (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
      f 12 = 12 ∧ (∀ i x, entry left i x.val = true ↔ entry right i (f x).val = true) := by
  let points := List.range 12
  let ls := points.map (fun v => key v left)
  let rs := points.map (fun v => key v right)
  have per : ls.Perm rs := by
    have start := (List.mergeSort_perm ls (· ≤ ·)).symm
    have stop := List.mergeSort_perm rs (· ≤ ·)
    change ls.mergeSort (· ≤ ·) = rs.mergeSort (· ≤ ·) at check
    rw [check] at start
    exact start.trans stop
  obtain ⟨u,v,vu,uv,inc,fix⟩ := equal_key_multiset left right points points
    List.nodup_range List.nodup_range (covered smallL) (covered smallR) per
  have above (x : Nat) (high : 12 ≤ x) : u x = x := by
    have out : x ∉ points := fun h => Nat.not_lt_of_ge high (List.mem_range.mp h)
    exact fix x out out
  have aboveInv (x : Nat) (high : 12 ≤ x) : v x = x := by
    exact (congrArg v (above x high)).symm.trans (vu x)
  have uBound (x : Fin 13) : u x.val < 13 := by
    apply Nat.lt_of_not_ge
    intro h
    have hi : 12 ≤ u x.val := by omega
    have eq := (vu x.val).symm.trans (aboveInv _ hi)
    omega
  have vBound (x : Fin 13) : v x.val < 13 := by
    apply Nat.lt_of_not_ge
    intro h
    have hi : 12 ≤ v x.val := by omega
    have eq := (uv x.val).symm.trans (above _ hi)
    omega
  exact ⟨fun x => ⟨u x.val,uBound x⟩,fun x => ⟨v x.val,vBound x⟩,
    fun x => Fin.ext (vu x.val),fun x => Fin.ext (uv x.val),
    Fin.ext (above 12 (Nat.le_refl 12)),fun i x => inc i x.val⟩

end E19CensusKey
#print axioms E19CensusKey.sound
