import CoreFamilies19
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Exact CRT coordinates for the three family prefilters. The second and third
coordinates are independent after fixing the first residue because 88 and 155
are coprime. This reduces a 52,514,000-class count to 652 short products. -/

namespace SierpinskiResidueCoordinates

open SierpinskiResidueFamilies

theorem unique_coordinates (r b c : ℕ) (hr : r < 3850) (hb : b < 88) (hc : c < 155) :
    ∃! k : Fin 52514000, k.val % 3850 = r ∧
      (k.val / 3850) % 88 = b ∧ (k.val / 3850) % 155 = c := by
  have cop : Nat.Coprime 88 155 := by decide
  let z := Nat.chineseRemainder cop b c
  have hz : (z : ℕ) < 13640 :=
    Nat.chineseRemainder_lt_mul cop b c (by decide) (by decide)
  have za : (z : ℕ)%88=b := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb] using z.property.1
  have zb : (z : ℕ)%155=c := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hc] using z.property.2
  let k : Fin 52514000 := ⟨r+3850*(z : ℕ),by omega⟩
  refine ⟨k,?_,?_⟩
  · change (r+3850*(z : ℕ))%3850=r ∧ ((r+3850*(z : ℕ))/3850)%88=b ∧
      ((r+3850*(z : ℕ))/3850)%155=c
    have quotient : (r+3850*(z : ℕ))/3850 = (z : ℕ) := by omega
    rw [quotient]
    exact ⟨by omega,za,zb⟩
  · intro w hw
    obtain ⟨w0,w1,w2⟩ := hw
    have wt : w.val/3850 < 13640 := by have := w.isLt; omega
    have h1 : w.val/3850 ≡ b [MOD 88] := by
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt hb] using w1
    have h2 : w.val/3850 ≡ c [MOD 155] := by
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt hc] using w2
    have eq := Nat.chineseRemainder_modEq_unique cop h1 h2
    change (w.val/3850)%13640 = (z : ℕ)%13640 at eq
    rw [Nat.mod_eq_of_lt wt,Nat.mod_eq_of_lt hz] at eq
    apply Fin.ext
    change w.val=r+3850*(z : ℕ)
    have div := Nat.mod_add_div w.val 3850
    omega

theorem second_coordinate (k : ℕ) :
    k%1936 = (k%3850+3850*((k/3850)%88))%1936 := by
  calc
    k%1936 = ((k%3850+3850*((k/3850)%88)) + 1936*(175*((k/3850)/88)))%1936 := by
      congr 1
      have a := Nat.mod_add_div k 3850
      have b := Nat.mod_add_div (k/3850) 88
      omega
    _ = _ := by rw [Nat.add_mul_mod_self_left]

theorem third_coordinate (k : ℕ) :
    k%3875 = (k%3850+3850*((k/3850)%155))%3875 := by
  calc
    k%3875 = ((k%3850+3850*((k/3850)%155)) + 3875*(154*((k/3850)/155)))%3875 := by
      congr 1
      have a := Nat.mod_add_div k 3850
      have b := Nat.mod_add_div (k/3850) 155
      omega
    _ = _ := by rw [Nat.add_mul_mod_self_left]

theorem survives_from_coordinates (k : ℕ) :
    survives k = (mask3850.testBit (k%3850) &&
      mask1936.testBit ((k%3850+3850*((k/3850)%88))%1936) &&
      mask3875.testBit ((k%3850+3850*((k/3850)%155))%3875)) := by
  unfold survives
  rw [second_coordinate k,third_coordinate k]

theorem periodic (k : ℕ) : survives (k+52514000) = survives k := by
  have a : (k+52514000)%3850 = k%3850 := by omega
  have b : (k+52514000)%1936 = k%1936 := by omega
  have c : (k+52514000)%3875 = k%3875 := by omega
  simp only [survives,a,b,c]

abbrev Coordinates := Fin 3850 × Fin 88 × Fin 155

def coordinates (k : Fin 52514000) : Coordinates :=
  (⟨k.val%3850,Nat.mod_lt _ (by decide)⟩,
   ⟨(k.val/3850)%88,Nat.mod_lt _ (by decide)⟩,
   ⟨(k.val/3850)%155,Nat.mod_lt _ (by decide)⟩)

private theorem uniquely_encoded (y : Coordinates) : ∃! k, coordinates k = y := by
  obtain ⟨r,b,c⟩ := y
  obtain ⟨k,⟨hr,hb,hc⟩,unique⟩ := unique_coordinates r.val b.val c.val r.isLt b.isLt c.isLt
  refine ⟨k,Prod.ext (Fin.ext hr) (Prod.ext (Fin.ext hb) (Fin.ext hc)),?_⟩
  intro w hw
  exact unique w ⟨congrArg (fun t : Coordinates => t.1.val) hw,
    congrArg (fun t : Coordinates => t.2.1.val) hw,
    congrArg (fun t : Coordinates => t.2.2.val) hw⟩

noncomputable def coordinateEquiv : Fin 52514000 ≃ Coordinates :=
  Equiv.ofBijective coordinates ⟨by
    intro x y he
    obtain ⟨t,_,unique⟩ := uniquely_encoded (coordinates y)
    exact (unique x he).trans (unique y rfl).symm,
    fun y => (uniquely_encoded y).exists⟩

def flag (b : Bool) : ℕ := if b then 1 else 0

private theorem flagTriple (a b c : Bool) :
    flag (a && b && c) = (if a then flag b * flag c else 0) := by
  cases a <;> cases b <;> cases c <;> decide

def columnB (r : Fin 3850) (b : Fin 88) : ℕ :=
  flag (mask1936.testBit ((r.val+3850*b.val)%1936))

def columnC (r : Fin 3850) (c : Fin 155) : ℕ :=
  flag (mask3875.testBit ((r.val+3850*c.val)%3875))

def coordinateWeight (z : Coordinates) : ℕ :=
  if mask3850.testBit z.1.val then columnB z.1 z.2.1 * columnC z.1 z.2.2 else 0

def fiberCount (r : Fin 3850) : ℕ :=
  if mask3850.testBit r.val then (∑ b : Fin 88, columnB r b) * (∑ c : Fin 155, columnC r c) else 0

private theorem one_weight (k : Fin 52514000) :
    flag (survives k.val) = coordinateWeight (coordinateEquiv k) := by
  change flag (survives k.val) = coordinateWeight (coordinates k)
  rw [survives_from_coordinates]
  exact flagTriple _ _ _

set_option maxRecDepth 25000 in
set_option maxHeartbeats 80000000 in
private theorem exact_fiber_sum : (∑ r : Fin 3850, fiberCount r) = 5960864 := by
  decide +kernel

/-- Exact census of all 52,514,000 classes in one common period. -/
theorem full_period_survivors : (∑ k : Fin 52514000, flag (survives k.val)) = 5960864 := by
  calc
    _ = ∑ z : Coordinates, coordinateWeight z :=
      Fintype.sum_equiv coordinateEquiv _ _ one_weight
    _ = ∑ r : Fin 3850, fiberCount r := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro r _
      rw [Fintype.sum_prod_type]
      cases h : mask3850.testBit r.val <;>
        simp [fiberCount,coordinateWeight,h,Finset.sum_mul,Finset.mul_sum]
    _ = 5960864 := exact_fiber_sum

end SierpinskiResidueCoordinates
