module

public import SparseGoodStep
import Mathlib.Tactic.Ring

public section
namespace A154258.ShiftDifference

/-- Count the elements of a set in the closed natural interval from 0 to H. -/
noncomputable def prefixCount (S : Set Nat) (H : Nat) : Nat := by
  classical
  exact ((Finset.range (H+1)).filter fun x => x∈S).card

private theorem next_le_pow (i : Nat) : i+1≤2^i := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ]; omega

private theorem exists_power (i : Nat) : ∃ k : Nat, i+1≤2^k := ⟨i,next_le_pow i⟩
private noncomputable def exponent (i : Nat) := Nat.find (exists_power i)
private theorem exponent_bound (i : Nat) : i+1≤2^(exponent i) := Nat.find_spec (exists_power i)
private theorem exponent_min (i k : Nat) (h : i+1≤2^k) : exponent i≤k := Nat.find_min' _ h

private theorem exponent_mono {i j : Nat} (h : i≤j) : exponent i≤exponent j :=
  exponent_min i _ (by have e := exponent_bound j; omega)

private noncomputable def scale (i : Nat) := 3*(192+exponent i)
private noncomputable def horizon (i : Nat) := 452*(i+1)*(scale i)^4

private theorem horizon_mono {i j : Nat} (h : i≤j) : horizon i≤horizon j := by
  have e := exponent_mono h
  have s : scale i≤scale j := by dsimp [scale]; omega
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left s 4)

private theorem short_horizon (i : Nat) : horizon i<2^(scale i) := by
  let k := 192+exponent i
  have hk : 192≤k := by dsimp [k]; omega
  have hsize : i+1≤2^k := Nat.le_trans (exponent_bound i)
    (Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [k]; omega))
  have hs : 36612<k^2 := by
    have w := Nat.pow_le_pow_left hk 2
    have t : 36612<192^2 := by decide
    omega
  have positive : 0<k^4 := Nat.pow_pos (by omega)
  have c := Nat.mul_lt_mul_of_pos_right hs positive
  have small : 452*(3*k)^4<k^6 := calc
    452*(3*k)^4 = 36612*k^4 := by ring
    _ < k^2*k^4 := c
    _ = k^6 := by ring
  have coeff := Nat.lt_of_lt_of_le small (pow_two_envelope k (by omega))
  have power : 0<2^k := Nat.pow_pos (by decide)
  calc
    horizon i=(i+1)*(452*(3*k)^4) := by dsimp [horizon,scale,k]; ring
    _ ≤ 2^k*(452*(3*k)^4) := Nat.mul_le_mul_right _ hsize
    _ < 2^k*2^k := Nat.mul_lt_mul_of_pos_left coeff power
    _ = 2^(k+k) := (Nat.pow_add ..).symm
    _ ≤ 2^(scale i) := Nat.pow_le_pow_right (by decide : 0<2) (by dsimp [scale,k]; omega)

private theorem distance_cap (i : Nat) : (attainedUpTo (horizon i)).card≤225*(scale i)^4 := by
  let j := scale i
  have hj : 64≤j := by dsimp [j,scale]; omega
  have d := dyadic_attained_bound j (horizon i) (by omega) (short_horizon i)
  have e := Nat.mul_le_mul (show 4*j+11≤5*j by omega) (show 2*j+6≤3*j by omega)
  calc
    (attainedUpTo (horizon i)).card ≤ ((4*j+11)*(2*j+6))^2 := d
    _ ≤ ((5*j)*(3*j))^2 := Nat.pow_le_pow_left e 2
    _ = 225*(scale i)^4 := by dsimp [j]; ring

private noncomputable def forbidden (A : Finset Nat) (H : Nat) : Finset Nat := by
  classical
  let pairs := A ×ˢ attainedUpTo H
  exact (A ∪ pairs.image (fun z => z.1+z.2)) ∪ pairs.image (fun z => z.1-z.2)

private theorem forbidden_card (A : Finset Nat) (H : Nat) :
    (forbidden A H).card ≤ A.card+2*(A.card*(attainedUpTo H).card) := by
  classical
  let pairs := A ×ˢ attainedUpTo H
  let plus := pairs.image (fun z => z.1+z.2)
  let minus := pairs.image (fun z => z.1-z.2)
  have p : plus.card≤pairs.card := Finset.card_image_le
  have m : minus.card≤pairs.card := Finset.card_image_le
  have a := Finset.card_union_le A plus
  have b := Finset.card_union_le (A∪plus) minus
  have c : pairs.card=A.card*(attainedUpTo H).card := Finset.card_product ..
  change ((A∪plus)∪minus).card ≤ _
  omega

private def separated (x y : Nat) : Prop :=
  x≠y ∧ (x<y → ¬Attained (y-x)) ∧ (y<x → ¬Attained (x-y))

private theorem value_in_window {d H : Nat} (h : Attained d) (pos : 0<d) (bd : d≤H) :
    d∈attainedUpTo H := by
  classical
  simp only [attainedUpTo, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨bd,pos,h⟩

private theorem outside_separated {A : Finset Nat} {H x y : Nat}
    (out : x∉forbidden A H) (hx : x≤H) (hy : y≤H) (old : y∈A) :
    separated x y := by
  classical
  have notold : x∉A := fun ax => out (Finset.mem_union_left _ (Finset.mem_union_left _ ax))
  refine ⟨fun eq => by subst y; exact notold old,?_,?_⟩
  · intro less got
    have d := value_in_window got (by omega) (show y-x≤H by omega)
    apply out
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(y,y-x),Finset.mem_product.mpr ⟨old,d⟩,by dsimp; omega⟩
  · intro less got
    have d := value_in_window got (by omega) (show x-y≤H by omega)
    apply out
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(y,x-y),Finset.mem_product.mpr ⟨old,d⟩,by dsimp; omega⟩

private structure Stage (i : Nat) where
  points : Finset Nat
  count : points.card=i
  bound : ∀ x∈points, x≤horizon i
  good : ∀ {x y}, x∈points → y∈points → x<y → ¬Attained (y-x)

private theorem augmentation {i : Nat} (S : Stage i) :
    ∃ x, x≤horizon i ∧ x∉S.points ∧ ∀ y∈S.points, separated x y := by
  classical
  let H := horizon i
  have f := forbidden_card S.points H
  rw [S.count] at f
  have c := Nat.mul_le_mul_left i (distance_cap i)
  change i * (attainedUpTo H).card ≤ i * (225 * (scale i)^4) at c
  have sp : 0<(scale i)^4 := Nat.pow_pos (by dsimp [scale]; omega)
  have budget : i+2*(i*(225*(scale i)^4)) < H+1 := by
    dsimp [H,horizon]
    have mono : i≤i*(scale i)^4 := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left i (show 1≤(scale i)^4 by omega)
    ring_nf at mono ⊢ <;> omega
  have few : (forbidden S.points H).card<H+1 := by omega
  have exist : ∃ x∈Finset.range (H+1), x∉forbidden S.points H := by
    by_contra missing
    have sub : Finset.range (H+1) ⊆ forbidden S.points H := by
      intro x hx
      by_contra out
      exact missing ⟨x,hx,out⟩
    have count := Finset.card_le_card sub
    rw [Finset.card_range] at count
    omega
  obtain ⟨x,inside,out⟩ := exist
  have hx : x≤H := by have b := Finset.mem_range.mp inside; omega
  exact ⟨x,hx,fun hx' => out (Finset.mem_union_left _ (Finset.mem_union_left _ hx')),
    fun y old => outside_separated out hx (S.bound y old) old⟩

private noncomputable def extend {i : Nat} (S : Stage i) : Stage (i+1) := by
  classical
  let x := Classical.choose (augmentation S)
  have hx := Classical.choose_spec (augmentation S)
  refine ⟨insert x S.points,by rw [Finset.card_insert_of_notMem hx.2.1,S.count],?_,?_⟩
  · intro y mem
    refine Nat.le_trans ?_ (horizon_mono (show i≤i+1 by omega))
    rcases Finset.mem_insert.mp mem with eq|old
    · simpa only [eq] using hx.1
    · exact S.bound y old
  · intro a b ha hb lt
    rcases Finset.mem_insert.mp ha with ha|ha
    · subst a
      rcases Finset.mem_insert.mp hb with hb|hb
      · omega
      · exact (hx.2.2 b hb).2.1 lt
    · rcases Finset.mem_insert.mp hb with hb|hb
      · subst b
        exact (hx.2.2 a ha).2.2 lt
      · exact S.good ha hb lt

private noncomputable def stages : (i : Nat) → Stage i
  | 0 => ⟨∅,rfl,by simp,by simp⟩
  | i+1 => extend (stages i)

private theorem nested (i : Nat) : (stages i).points⊆(stages (i+1)).points :=
  fun _ h => Finset.mem_insert_of_mem h

private theorem stages_subset {i j : Nat} (h : i≤j) : (stages i).points⊆(stages j).points := by
  induction h with
  | refl => exact fun _ hx => hx
  | step h ih => exact fun x hx => nested _ (ih hx)

/-- A single infinite set of offsets has no attained difference and has at least n
elements by the displayed height. Thus the nth smallest offset, with indexing from
one, satisfies the same bound, even when the construction chose earlier offsets
out of numerical order. -/
theorem infinite_universally_disjoint_offsets :
    ∃ S : Set Nat, (∀ {x y}, x∈S → y∈S → x<y → ¬Attained (y-x)) ∧
      ∀ n k : Nat, n+1≤2^k → n≤prefixCount S (452*(n+1)*(3*(192+k))^4) := by
  classical
  let S : Set Nat := {x | ∃ i, x∈(stages i).points}
  refine ⟨S,?_,?_⟩
  · intro x y hx hy lt
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    exact (stages (max i j)).good (stages_subset (Nat.le_max_left ..) hi)
      (stages_subset (Nat.le_max_right ..) hj) lt
  · intro n k cap
    let H := 452*(n+1)*(3*(192+k))^4
    have ex := exponent_min n k cap
    have sc : scale n≤3*(192+k) := by dsimp [scale]; omega
    have large : horizon n≤H := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sc 4)
    have sub : (stages n).points ⊆ (Finset.range (H+1)).filter (fun x => x∈S) := by
      intro x hx
      have b := (stages n).bound x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),n,hx⟩
    have count := Finset.card_le_card sub
    rw [(stages n).count] at count
    exact count

/-- The conclusion applies simultaneously to all translates and all choices of summand. -/
theorem offsets_share_no_summand {S : Set Nat}
    (separated_set : ∀ {x y}, x∈S → y∈S → x<y → ¬Attained (y-x))
    {x y n p s t b u : Nat} (hx : x∈S) (hy : y∈S) (lt : x<y)
    (a : Eligible s t) (c : Eligible b u)
    (low : p+shift s t=n+x) (high : p+shift b u=n+y) : False := by
  apply separated_set hx hy lt
  exact ⟨s,t,b,u,a,c,Or.inl (by omega)⟩

#print axioms offsets_share_no_summand
#print axioms infinite_universally_disjoint_offsets

end A154258.ShiftDifference
