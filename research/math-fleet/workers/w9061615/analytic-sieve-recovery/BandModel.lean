import VariableMass
import VariableMoments
import BandPartition
import OffsetMass

/-! Define the band endpoints and truncation orders, and prove the tail mass bound. -/

namespace Fleet687.Bonferroni

open Finset Nat

def topEdge : ℕ → ℕ
  | 0 => 65536
  | 1 => 34200
  | 2 => 17600
  | 3 => 10100
  | 4 => 6300
  | 5 => 2650
  | 6 => 1250
  | 7 => 650
  | 8 => 360
  | 9 => 140
  | _ => 64

def topHalfOrder : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 3
  | 9 => 3
  | _ => 0

def bandEnd (c m j : ℕ) : ℕ :=
  2^(if j<10 then topEdge j*(c*2^m) else (64*c)*2^(m-(j-10)))

def bandOrder (c m j : ℕ) : ℕ :=
  if j<10 then topHalfOrder j else if j<10+m then 4+(j-10)/2 else 2^(64*c)+1

def bandCap (x c m j : ℕ) : ℕ := min x (bandEnd c m j)

def bandSet (x c m : ℕ) : ℕ → Finset ℕ := bandPrimes x (bandEnd c m) (10+m)

theorem band_end_front (c m j : ℕ) (early : j≤10) :
    bandEnd c m j = 2^(topEdge j*(c*2^m)) := by
  by_cases front : j<10
  · simp only [bandEnd,if_pos front]
  · have eqn : j=10 := by omega
    subst j
    simp only [bandEnd,Nat.lt_irrefl,if_false,Nat.sub_self,Nat.sub_zero]
    change 2^((64*c)*2^m) = 2^(64*(c*2^m))
    rw [Nat.mul_assoc]

theorem band_end_tail (c m j : ℕ) :
    bandEnd c m (10+j) = 2^((64*c)*2^(m-j)) := by
  simp only [bandEnd,if_neg (by omega : ¬10+j<10),show 10+j-10=j by omega]

theorem band_end_anti (c m : ℕ) : Antitone (bandEnd c m) := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases front : j<10
  · rw [band_end_front c m (j+1) (by omega),band_end_front c m j (by omega)]
    have table : ∀ i : Fin 10,topEdge (i.val+1)≤topEdge i.val := by decide
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (table ⟨j,front⟩))
  · obtain ⟨i,eqn⟩ := Nat.exists_eq_add_of_le (show 10≤j by omega)
    subst j
    rw [show 10+i+1=10+(i+1) by omega,band_end_tail,band_end_tail]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem band_top_subset (x c m j : ℕ) (early : j<10) :
    bandSet x c m j ⊆ (Ioc (2^(topEdge (j+1)*(c*2^m))) (2^(topEdge j*(c*2^m)))).filter Nat.Prime := by
  intro p hp
  change p∈bandPrimes x (bandEnd c m) (10+m) j at hp
  rw [bandPrimes,if_pos (by omega : j<10+m)] at hp
  obtain ⟨q,lo,hi⟩ := mem_filter.mp hp
  rw [band_end_front c m (j+1) (by omega)] at lo
  rw [band_end_front c m j (by omega)] at hi
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,(mem_primesLE.mp q).2⟩

theorem band_tail_mass (x c m j : ℕ) (early : j < m) (base : 1024≤c) :
    (∑ p ∈ bandSet x c m (10+j),(p:ℝ)⁻¹) ≤ 4/5 := by
  let a := (64*c)*2^(m-(j+1))
  have high : 162≤a := by
    dsimp only [a]
    have h := Nat.mul_le_mul (by omega : 162≤64*c) (show (1:ℕ)≤2^(m-(j+1)) by positivity)
    simpa only [Nat.mul_one] using h
  apply (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)).trans (offset_square_mass a high)
  intro p hp
  change p∈bandPrimes x (bandEnd c m) (10+m) (10+j) at hp
  rw [bandPrimes,if_pos (by omega : 10+j<10+m)] at hp
  obtain ⟨q,lo,hi⟩ := mem_filter.mp hp
  rw [show 10+j+1=10+(j+1) by omega,band_end_tail] at lo
  rw [band_end_tail] at hi
  have matchUpper : ((2:ℕ)^a)^2 = 2^((64*c)*2^(m-j)) := by
    rw [←pow_mul,show m-j=(m-(j+1))+1 by omega,pow_succ (2:ℕ) (m-(j+1))]
    dsimp only [a]
    congr 1
    ring
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,matchUpper.symm ▸ hi⟩,(mem_primesLE.mp q).2⟩

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.band_end_front
#print axioms Fleet687.Bonferroni.band_end_tail
#print axioms Fleet687.Bonferroni.band_end_anti
#print axioms Fleet687.Bonferroni.band_top_subset
#print axioms Fleet687.Bonferroni.band_tail_mass
