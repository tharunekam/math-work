namespace DensityUniform

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

/-- The list interface between the self-delimited header and the clause scanner. -/
private def clauses {n m : ℕ} (I : Fin m → Fin 3 → Fin n × Bool) : List (Fin 3 → ℕ × Bool) :=
  (List.finRange m).map fun j i => ((I j i).1.val, (I j i).2)

private theorem encoding {n m : ℕ} (I : Fin m → Fin 3 → Fin n × Bool) :
    encInst I = encNat n ++ encNat m ++ (clauses I).flatMap ClausePrefix.clause := by
  simp only [encInst, clauses, ClausePrefix.clause, List.flatMap_map]

private theorem payload_size (cs : List (Fin 3 → ℕ × Bool)) :
    cs.length ≤ (cs.flatMap ClausePrefix.clause).length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have nonempty : 0 < (ClausePrefix.clause c).length := by
      rw [ClausePrefix.clause_expand]
      exact Nat.succ_pos _
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

private theorem take_clauses {n m t : ℕ} (ht : t ≤ m) (I : Fin m → Fin 3 → Fin n × Bool) :
    (clauses I).take t = clauses (fun j : Fin t => I (Fin.castLE ht j)) := by
  apply List.ext_getElem
  · simp [clauses, Nat.min_eq_left ht]
  · intro i hi hj
    simp [clauses, List.getElem_finRange, Fin.castLE]


theorem natural_crop (d D : ℕ) (hpos : 0 < D) (enough : d ≤ D) (n : ℕ)
    (I : Fin (D*n) → Fin 3 → Fin n × Bool) :
    ClausePrefix.parse (DensityHeader.preprocess d 1 (encInst I)) =
      encInst (fun j : Fin (d*n) => I (Fin.castLE (Nat.mul_le_mul_right n enough) j)) := by
  let cs := clauses I
  let e := ClausePrefix.clause
  have le := Nat.mul_le_mul_right n enough
  have len : cs.length = D*n := by simp [cs,clauses]
  have nle : n ≤ (cs.flatMap e).length :=
    Nat.le_trans (by simpa using Nat.mul_le_mul_right n hpos : n ≤ D*n)
      (len ▸ payload_size cs)
  have header := DensityHeader.preprocess_counts d 1 D n (cs.flatMap e) nle
  simp only [Nat.div_one] at header
  calc
    ClausePrefix.parse (DensityHeader.preprocess d 1 (encInst I)) =
        ClausePrefix.parse (List.replicate (d*n) true ++ [false] ++ encNat n ++ encNat (d*n) ++ cs.flatMap e) := by
          rw [encoding I]; exact congrArg ClausePrefix.parse header
    _ = encNat n ++ encNat (d*n) ++ (cs.take (d*n)).flatMap e :=
      ClausePrefix.correct n (d*n) cs (by simpa only [len] using le)
    _ = encInst (fun j : Fin (d*n) => I (Fin.castLE le j)) := by
      rw [encoding (fun j : Fin (d*n) => I (Fin.castLE le j)), ← take_clauses le I]


/-- One and the same fixed program works for every greater density. The only
composition primitive is the separately attributed stack-machine theorem. -/
theorem uniform_all_densities (d : ℕ) (hd : 0 < d) (f : List Bool → Bool)
    (hf : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (fun b : Bool => [b]) f)) :
    ∃ g : List Bool → Bool, Nonempty (Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) g) ∧
      ∀ D (enough : d ≤ D) (n : ℕ) (I : Fin (D*n) → Fin 3 → Fin n × Bool),
        g (encInst I) = f (encInst (fun j : Fin (d*n) => I (Fin.castLE (Nat.mul_le_mul_right n enough) j))) := by
  let pre := DensityHeader.preprocess d 1
  let clip := ClausePrefix.parse ∘ pre
  have hp := DensityHeader.preprocess_polytime d (by decide : 0 < 1)
  have hc := Lax218471Proofs.Combinators.comp (ea := (id : List Bool → List Bool))
    (eb := (id : List Bool → List Bool)) (ec := (id : List Bool → List Bool))
    (f := pre) (g := ClausePrefix.parse) hp ClausePrefix.polytime
  refine ⟨f ∘ clip, Lax218471Proofs.Combinators.comp
    (ea := (id : List Bool → List Bool)) (eb := (id : List Bool → List Bool))
    (ec := fun b : Bool => [b]) (f := clip) (g := f) hc hf, ?_⟩
  intro D enough n I
  exact congrArg f (natural_crop d D (Nat.lt_of_lt_of_le hd enough) enough n I)

end DensityUniform
