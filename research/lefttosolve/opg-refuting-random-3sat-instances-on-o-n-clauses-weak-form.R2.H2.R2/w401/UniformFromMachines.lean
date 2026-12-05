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
  | nil => exact le_rfl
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

/-- Cut an instance at a fixed source density, independently of its larger ambient density.
Uses the three previously assembled machines, including the composition implementation
of Szymon Toruńczyk and GPT. The finite-range encoding and prefix identity follow
@chenran818's registered R2.H1.R1 reduction. -/
theorem uniform_from_machines (d : ℕ) (hd : 3 ≤ d) (f : List Bool → Bool)
    (hf : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (fun b : Bool => [b]) f)) :
    ∃ g : List Bool → Bool, Nonempty (Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) g) ∧
      ∀ (k : ℕ) (enough : d ≤ 2^k) (n : ℕ) (I : Fin (2^k*n) → Fin 3 → Fin n × Bool),
        g (encInst I) = f (encInst (fun j : Fin (d*n) => I (Fin.castLE (Nat.mul_le_mul_right n enough) j))) := by
  let pre := DensityHeader.preprocess (d : ℚ).num.natAbs (d : ℚ).den
  let cut := ClausePrefix.parse ∘ pre
  have hpre := DensityHeader.preprocess_polytime (d : ℚ).num.natAbs (d : ℚ).den_pos
  have hcut := Lax218471Proofs.Combinators.comp (ea := (id : List Bool → List Bool))
    (eb := (id : List Bool → List Bool)) (ec := (id : List Bool → List Bool))
    (f := pre) (g := ClausePrefix.parse) hpre ClausePrefix.polytime
  refine ⟨f ∘ cut, Lax218471Proofs.Combinators.comp
    (ea := (id : List Bool → List Bool)) (eb := (id : List Bool → List Bool))
    (ec := fun b : Bool => [b]) (f := cut) (g := f) hcut hf, ?_⟩
  intro k enough n I
  let le := Nat.mul_le_mul_right n enough
  let cs := clauses I
  have size : cs.length = 2^k*n := by simp [cs, clauses]
  have ld : d*n ≤ cs.length := by rw [size]; exact le
  have lb : 2^k*n ≤ (cs.flatMap ClausePrefix.clause).length := size ▸ payload_size cs
  have pos : 0 < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have en : (d : ℚ) ≤ ((2^k : ℕ) : ℚ) := by exact_mod_cast enough
  have floor_eq : ⌊(d : ℚ) * (n : ℚ)⌋.toNat = d*n := by
    calc
      ⌊(d : ℚ) * (n : ℚ)⌋.toNat = ⌊((d*n : ℕ) : ℚ)⌋.toNat := by rw [Nat.cast_mul]
      _ = d*n := by simp
  have header := DensityHeader.preprocess_valid (d : ℚ) (2^k) pos en n
    (cs.flatMap ClausePrefix.clause) lb
  change pre (encNat n ++ encNat (2^k*n) ++ cs.flatMap ClausePrefix.clause) =
    List.replicate ⌊(d : ℚ) * (n : ℚ)⌋.toNat true ++ [false] ++ encNat n ++
      encNat ⌊(d : ℚ) * (n : ℚ)⌋.toNat ++ cs.flatMap ClausePrefix.clause at header
  rw [floor_eq] at header
  change f (ClausePrefix.parse (pre (encInst I))) = f (encInst _)
  apply congrArg f
  calc
    ClausePrefix.parse (pre (encInst I)) =
        ClausePrefix.parse (List.replicate (d*n) true ++ [false] ++ encNat n ++
          encNat (d*n) ++ cs.flatMap ClausePrefix.clause) := by rw [encoding I, header]
    _ = encNat n ++ encNat (d*n) ++ (cs.take (d*n)).flatMap ClausePrefix.clause :=
      ClausePrefix.correct n (d*n) cs ld
    _ = encInst (fun j : Fin (d*n) => I (Fin.castLE le j)) := by
      rw [encoding (fun j : Fin (d*n) => I (Fin.castLE le j)), ← take_clauses le I]

end DensityUniform
