import Mathlib

namespace E138Regularity.Higher

/-- Partition every original site into consecutive disjoint blocks. Each
block has at least K and fewer than 2K sites. The final block absorbs the
whole remainder, including when there is only one block. -/
theorem full_ordinary_grid_partition (p K : ℕ) (kp : 0 < K) (fit : K ≤ p) :
    ∃ len : Fin (p/K) → ℕ,
      (∀ b, K ≤ len b ∧ len b < 2*K ∧ b.val*K+len b ≤ p) ∧
      Function.Injective (fun z : (b : Fin (p/K)) × Fin (len b) => z.1.val*K+z.2.val) ∧
      ∀ t < p, ∃ z : (b : Fin (p/K)) × Fin (len b), z.1.val*K+z.2.val = t := by
  let B := p/K
  have positive : 1 ≤ B := (Nat.le_div_iff_mul_le kp).mpr (by simpa using fit)
  have euclid (x : ℕ) : (x/K)*K+x%K=x := by
    calc
      _ = x%K+K*(x/K) := by ac_rfl
      _ = x := Nat.mod_add_div x K
  have de : B*K+p%K=p := euclid p
  let len (b : Fin B) := if b.val+1=B then K+p%K else K
  have lastEnd (b : Fin B) (last : b.val+1=B) : b.val*K+len b=p := by
    rw [show len b = K+p%K by simp [len,last]]
    calc
      _ = (b.val+1)*K+p%K := by ring
      _ = p := by rw [last]; exact de
  have size (b : Fin B) : K ≤ len b ∧ len b < 2*K ∧ b.val*K+len b ≤ p := by
    have rem := Nat.mod_lt p kp
    by_cases last : b.val+1=B
    · have eq := lastEnd b last
      have value : len b=K+p%K := by simp [len,last]
      omega
    · have value : len b=K := by simp [len,last]
      have bound := Nat.mul_le_mul_right K b.isLt
      rw [Nat.succ_mul] at bound
      omega
  refine ⟨len, size, ?_, ?_⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ eq
    change i.val*K+u.val=j.val*K+v.val at eq
    have earlier (a b : Fin B) (x : Fin (len a)) (y : Fin (len b))
        (lt : a.val < b.val) : a.val*K+x.val < b.val*K+y.val := by
      have last : a.val+1 ≠ B := by have h := b.isLt; omega
      have hx : x.val < K := by simpa only [len, if_neg last] using x.isLt
      calc
        _ < a.val*K+K := Nat.add_lt_add_left hx _
        _ = (a.val+1)*K := (Nat.succ_mul _ _).symm
        _ ≤ b.val*K := Nat.mul_le_mul_right _ lt
        _ ≤ _ := Nat.le_add_right _ _
    have eqI : i=j := by
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with low | same | high
      · exact False.elim ((earlier i j u v low).ne eq)
      · exact same
      · exact False.elim ((earlier j i v u high).ne eq.symm)
    subst j
    have eqU : u=v := Fin.ext (Nat.add_left_cancel eq)
    cases eqU
    rfl
  · intro t ht
    by_cases full : t < B*K
    · let b : Fin B := ⟨t/K, (Nat.div_lt_iff_lt_mul kp).mpr full⟩
      let j : Fin (len b) := ⟨t%K, (Nat.mod_lt t kp).trans_le (size b).1⟩
      exact ⟨⟨b,j⟩, euclid t⟩
    · let b : Fin B := ⟨B-1, by omega⟩
      have last : b.val+1=B := by dsimp only [b]; omega
      have upper := lastEnd b last
      have lower : b.val*K ≤ t :=
        (Nat.mul_le_mul_right K b.isLt.le).trans (Nat.le_of_not_gt full)
      let j : Fin (len b) := ⟨t-b.val*K, by omega⟩
      exact ⟨⟨b,j⟩, Nat.add_sub_of_le lower⟩

/-- The same complete partition, along any original nonzero cyclic
step, is an actual bijection to the entire field. No exceptions need to
be charged for thin support or for a short terminal chain. -/
theorem full_cyclic_grid_partition {p K : ℕ} [Fact p.Prime] (kp : 0 < K) (fit : K ≤ p)
    (a q : ZMod p) (nz : q ≠ 0) :
    ∃ len : Fin (p/K) → ℕ,
      (∀ b, K ≤ len b ∧ len b < 2*K ∧ b.val*K+len b ≤ p) ∧
      Function.Bijective (fun z : (b : Fin (p/K)) × Fin (len b) =>
        a+q*((z.1.val*K+z.2.val : ℕ) : ZMod p)) := by
  obtain ⟨len, size, inj, onto⟩ := full_ordinary_grid_partition p K kp fit
  refine ⟨len, size, ?_, ?_⟩
  · intro x y eq
    have short (z : (b : Fin (p/K)) × Fin (len b)) : z.1.val*K+z.2.val < p :=
      (Nat.add_lt_add_left z.2.isLt _).trans_le (size z.1).2.2
    have e := congrArg ZMod.val (mul_left_cancel₀ nz (add_left_cancel eq))
    rw [ZMod.val_natCast_of_lt (short x), ZMod.val_natCast_of_lt (short y)] at e
    exact inj e
  · intro x
    let u := (x-a)/q
    obtain ⟨z, hz⟩ := onto u.val u.val_lt
    refine ⟨z, ?_⟩
    change a+q*((z.1.val*K+z.2.val:ℕ):ZMod p)=x
    rw [hz, ZMod.natCast_zmod_val]
    dsimp only [u]
    field_simp [nz] <;> ring

end E138Regularity.Higher
