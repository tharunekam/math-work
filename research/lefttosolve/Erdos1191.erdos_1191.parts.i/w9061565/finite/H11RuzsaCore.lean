import H11RuzsaData
import RuzsaDecoder

namespace H11RuzsaCore

instance prime2011 : Fact (Nat.Prime 2011) := ⟨by norm_num⟩

def unit35 : Kˣ := Units.mk0 (35 : K) (by decide)

def indexProjection : ℤ →+ Additive Kˣ where
  toFun z := Additive.ofMul (unit35 ^ z)
  map_zero' := by change unit35 ^ (0 : ℤ) = 1; exact zpow_zero _
  map_add' z w := by change unit35 ^ (z+w) = unit35^z * unit35^w; exact zpow_add _ _ _

def chart : RuzsaDecoder.Chart ℤ (Additive Kˣ) K where
  index := indexProjection
  ordinate := (Int.castRingHom K).toAddMonoidHom
  exp v := (Additive.toMul v : Kˣ)
  exp_zero := rfl
  exp_add _ _ := rfl
  exp_injective := fun _ _ h => Units.ext h
  indexShift := 0
  scale := 1248
  scale_ne_zero := by decide
  intercept := 690

theorem phase_nat (n : ℕ) : chart.exp (chart.index (n : ℤ)) = fast n := by
  rw [fast_eq_pow]
  change ((unit35 ^ (n : ℤ) : Kˣ) : K) = (35:K)^n
  simp only [zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

theorem ordinate_nat (n : ℕ) : chart.ordinate (n : ℤ) = (n : K) := by
  change ((n : ℤ) : K) = (n:K)
  simp

theorem point_graph (i : Fin 1988) : chart.OnGraph (point i : ℤ) := by
  change chart.ordinate (point i : ℤ) = 1248 * chart.exp (chart.index (point i : ℤ) + 0) + 690
  rw [add_zero, phase_nat, ordinate_nat]
  exact (point_data i).2.2

def coreNat : Set ℕ := Set.range point
def coreInt : Set ℤ := Set.range (fun i : Fin 1988 => (point i : ℤ))

theorem core_subset_original :
    coreNat ⊆ Set.range (fun i : Fin 2049 => H11Obstruction.mark i.val) := by
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨oldIndex i.val,(point_data i).1⟩,rfl⟩

theorem index_injOn : Set.InjOn chart.index coreInt := by
  rintro a ⟨i,rfl⟩ b ⟨j,rfl⟩ he
  have h := congrArg chart.exp he
  simp only [phase_nat] at h
  have hs := congrArg (fun v : K => slot v.val) h
  change slot (fast (point i)).val = slot (fast (point j)).val at hs
  rw [slot_point i, slot_point j] at hs
  have hij : i = j := Fin.ext (by omega)
  rw [hij]

theorem core_int_isSidon : IsSidon coreInt := by
  refine RuzsaDecoder.core_isSidon chart ?_ index_injOn
  rintro _ ⟨i,rfl⟩
  exact point_graph i

theorem core_isSidon : IsSidon coreNat := by
  rintro a ⟨i,rfl⟩ b ⟨j,rfl⟩ u ⟨k,rfl⟩ v ⟨l,rfl⟩ hs
  have ht : (point i : ℤ) + (point k : ℤ) = (point j : ℤ) + (point l : ℤ) := by
    exact_mod_cast hs
  have h := core_int_isSidon (point i : ℤ) ⟨i,rfl⟩ (point j : ℤ) ⟨j,rfl⟩
    (point k : ℤ) ⟨k,rfl⟩ (point l : ℤ) ⟨l,rfl⟩ ht
  rcases h with h | h
  · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem core_ncard : coreNat.ncard = 1988 := by
  simpa [coreNat] using Set.ncard_range_of_injective point_injective

theorem phase_of_difference {a b z : ℕ} (h : b = a+z) :
    chart.exp (chart.index (b:ℤ) - chart.index (a:ℤ)) = fast z := by
  have hd : (b:ℤ) - (a:ℤ) = (z:ℤ) := by omega
  rw [← map_sub, hd, phase_nat]

private theorem distinct_core_indices {i j : Fin 1988} (hne : i ≠ j) :
    chart.index (point j : ℤ) ≠ chart.index (point i : ℤ) := by
  intro h
  have hz := index_injOn (show (point j : ℤ) ∈ coreInt from ⟨j,rfl⟩)
    (show (point i : ℤ) ∈ coreInt from ⟨i,rfl⟩) h
  have hn : point j = point i := by exact_mod_cast hz
  exact hne (point_injective hn).symm

theorem lower_phase_of_difference {i j : Fin 1988} {z : ℕ} (hne : i ≠ j)
    (h : point j = point i+z) :
    fast (point i) = (z:K)/(1248*(fast z-1)) := by
  have hd : (point j : ℤ) - (point i : ℤ) = (z:ℤ) := by omega
  have hv : chart.ordinate (point j : ℤ) - chart.ordinate (point i : ℤ) = (z:K) := by
    rw [← map_sub, hd, ordinate_nat]
  have he := RuzsaDecoder.decode_lower chart (point_graph i) (point_graph j)
    (distinct_core_indices hne)
  change chart.exp (chart.index (point i : ℤ)+0) = _ at he
  rw [add_zero, phase_nat, hv, phase_of_difference h] at he
  exact he

theorem phase_ne_one_of_difference {i j : Fin 1988} {z : ℕ} (hne : i ≠ j)
    (h : point j = point i+z) : fast z ≠ 1 := by
  intro he
  have hd := (phase_of_difference h).trans (he.trans chart.exp_zero.symm)
  exact distinct_core_indices hne (sub_eq_zero.mp (chart.exp_injective hd))

theorem upper_phase_of_difference {i j : Fin 1988} {z : ℕ} (h : point j = point i+z) :
    fast (point j) = fast (point i)*fast z := by
  simp only [fast_eq_pow, h, pow_add]

end H11RuzsaCore
