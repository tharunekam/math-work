import NestedSieveRoots

/-! Finite-period upper bounds from the local exclusions of the registered
nested divisor condition. The CRT constructor can be iterated at arbitrary
pairwise coprime moduli. -/

namespace SierpinskiNestedSieve

/-- A finite set of congruence classes containing all integers with the first
registered universal exclusion. -/
structure Wheel (m : ℕ) where
  classes : Finset (ZMod m)
  contains : ∀ n : ℕ, free n → (n : ZMod m) ∈ classes

noncomputable def primeWheel (q S : ℕ) [Fact q.Prime] (large : 5*S^2 < q) : Wheel q := by
  classical
  exact ⟨(residues q S)ᶜ, fun _ h => Finset.mem_compl.mpr (avoids_residues large h)⟩

theorem primeWheel_card (q S : ℕ) [Fact q.Prime] (large : 5*S^2 < q) :
    (primeWheel q S large).classes.card = q - 2 * (indices q S).card := by
  classical
  simp only [primeWheel, Finset.card_compl, ZMod.card, card_residues q S large]

/-- A CRT product preserves the containment assertion as well as the exact
product cardinality of the retained local classes. -/
noncomputable def Wheel.combine {m k : ℕ} (a : Wheel m) (b : Wheel k)
    (cop : m.Coprime k) : Wheel (m*k) := by
  classical
  let crt := ZMod.chineseRemainder cop
  refine ⟨(a.classes ×ˢ b.classes).map crt.symm.toEquiv.toEmbedding, ?_⟩
  intro n free_n
  apply Finset.mem_map.mpr
  refine ⟨((n : ZMod m), (n : ZMod k)), Finset.mem_product.mpr
    ⟨a.contains n free_n, b.contains n free_n⟩, ?_⟩
  change crt.symm (n : ZMod m × ZMod k) = (n : ZMod (m*k))
  exact map_natCast crt.symm n

theorem Wheel.combine_card {m k : ℕ} (a : Wheel m) (b : Wheel k) (cop : m.Coprime k) :
    (a.combine b cop).classes.card = a.classes.card * b.classes.card := by
  classical
  simp only [Wheel.combine, Finset.card_map, Finset.card_product]

/-- An initial segment fitting inside L complete periods contains at most
L times the number of retained classes. -/
theorem Wheel.card_free_below {m L N : ℕ} (a : Wheel m) (hm : 0 < m) (bound : N ≤ L*m) :
    Nat.card {n : Fin N // free n.val} ≤ L * a.classes.card := by
  classical
  let encode (n : {j : Fin N // free j.val}) : Fin L × a.classes :=
    (⟨n.val.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (n.val.isLt.trans_le bound)⟩,
     ⟨(n.val.val : ZMod m), a.contains _ n.property⟩)
  have injective : Function.Injective encode := by
    intro a₁ a₂ same
    have quot : a₁.val.val / m = a₂.val.val / m :=
      congrArg (fun p : Fin L × a.classes => p.1.val) same
    have casts : (a₁.val.val : ZMod m) = (a₂.val.val : ZMod m) :=
      congrArg (fun p : Fin L × a.classes => p.2.val) same
    have rem := (ZMod.natCast_eq_natCast_iff' _ _ m).mp casts
    apply Subtype.ext
    apply Fin.ext
    calc
      a₁.val.val = a₁.val.val % m + m * (a₁.val.val / m) := (Nat.mod_add_div _ _).symm
      _ = a₂.val.val % m + m * (a₂.val.val / m) := by rw [quot, rem]
      _ = a₂.val.val := Nat.mod_add_div _ _
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    using Fintype.card_le_of_injective encode injective

/-- The same period bound holds for the full, two-branch registered predicate. -/
theorem Wheel.card_registered_below {m L N : ℕ} (a : Wheel m) (hm : 0 < m) (bound : N ≤ L*m) :
    Nat.card {n : Fin N // registered n.val} ≤ L * a.classes.card := by
  classical
  let relax (n : {j : Fin N // registered j.val}) : {j : Fin N // free j.val} :=
    ⟨n.val, registered_free n.property⟩
  have faithful : Function.Injective relax := by
    intro x y eqn
    exact Subtype.ext (congrArg Subtype.val eqn)
  have lower : Nat.card {j : Fin N // registered j.val} ≤ Nat.card {j : Fin N // free j.val} := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective relax faithful
  exact lower.trans (a.card_free_below hm bound)

theorem Wheel.card_registered_cutoff {m : ℕ} (a : Wheel m) (hm : 0 < m) (N : ℕ) :
    Nat.card {n : Fin N // registered n.val} ≤ (N/m+1) * a.classes.card := by
  apply a.card_registered_below hm
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (N/m) m]
  have reconstruct := Nat.mod_add_div N m
  have remainder := Nat.mod_lt N hm
  omega

theorem paired_prime_bound {q r S T L N : ℕ} [Fact q.Prime] [Fact r.Prime]
    (cop : q.Coprime r) (largeq : 5*S^2 < q) (larger : 5*T^2 < r) (bound : N ≤ L*(q*r)) :
    Nat.card {n : Fin N // registered n.val} ≤
      L * ((q - 2*(indices q S).card) * (r - 2*(indices r T).card)) := by
  have pos := Nat.mul_pos (Fact.out : q.Prime).pos (Fact.out : r.Prime).pos
  have h := ((primeWheel q S largeq).combine (primeWheel r T larger) cop).card_registered_below pos bound
  simpa only [Wheel.combine_card, primeWheel_card] using h

end SierpinskiNestedSieve
