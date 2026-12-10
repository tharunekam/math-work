import CopyCore

/- A semantic checker for parent traces on the selected E107 basis.
   Session sess-20261210-0037-a639. Original selection, solver, unit
   projection and resolution soundness retain their authors' credits. -/

namespace E107SupportA639

open Fleet107 OMA.E107CompactProof E107Optimized.LazyResolution

/- Only the proof needs log2. Reduction of a concrete trace uses the
   two overlap masks and tests for a single bit by clearing its low bit. -/
private theorem one_bit {m : Nat} (nz : m ≠ 0) (h : m &&& (m - 1) = 0) :
    m = (1 : Nat) <<< m.log2 := by
  rw [Nat.one_shiftLeft]
  obtain ⟨lo, hi⟩ := (Nat.log2_eq_iff (k := m.log2) nz).mp rfl
  apply Nat.le_antisymm _ lo
  apply Nat.le_of_not_gt
  intro large
  have prev : (m - 1).testBit m.log2 = true :=
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)
  have pair := congrArg (fun n : Nat => n.testBit m.log2) h
  simp [Nat.testBit_and, Nat.testBit_log2 nz, prev] at pair

private def remove (a b : Clause) (m : Nat) : Clause :=
  if m = 0 then a
  else if m &&& (m - 1) = 0 then
    ⟨(a.pos ^^^ m) ||| b.pos, a.neg ||| (b.neg ^^^ m)⟩
  else a

private theorem remove_holds {a b : Clause} {v : Nat → Bool} (m : Nat)
    (ha : a.Holds v) (hb : b.Holds v) : (remove a b m).Holds v := by
  unfold remove
  split
  · exact ha
  next nz =>
    split
    next h =>
      have eq : m = (1 : Nat) <<< m.log2 := one_bit nz h
      rw [eq]
      exact Clause.holds_cut _ ha hb
    · exact ha

def combine (a b : Clause) : Clause :=
  if a.pos &&& b.neg = 0 then remove b a (b.pos &&& a.neg)
  else remove a b (a.pos &&& b.neg)

theorem combine_holds {a b : Clause} {v : Nat → Bool}
    (ha : a.Holds v) (hb : b.Holds v) : (combine a b).Holds v := by
  unfold combine
  split
  · exact remove_holds _ hb ha
  · exact remove_holds _ ha hb

private def basis (i : List Nat) : DB :=
  E107Optimized.LazyResolution.caseDB (ofReader 9538 packedClause) i

private def unpack : Nat → Nat → Clause
  | 0, _ => Fleet107.empty
  | n + 1, z =>
    let w := z &&& 4095
    if w = 0 then Fleet107.empty else
      let c := unpack n (z >>> 12)
      let mask := (1 : Nat) <<< ((w - 1) / 2)
      if w % 2 = 1 then ⟨c.pos ||| mask, c.neg⟩ else ⟨c.pos, c.neg ||| mask⟩

abbrev Chunks := Nat → Nat × Nat

private def predicted (chunks : Chunks) (j : Nat) : Clause :=
  let pair := chunks (j / 64)
  let pos := (pair.1 >>> (12 * (j % 64))) &&& 4095
  unpack 128 (pair.2 >>> (12 * pos))

def atId (i : List Nat) (chunks : Chunks) (j : Nat) : Clause :=
  if j < 9552 then E107Optimized.LazyResolution.read (basis i) j else predicted chunks (j - 9552)

private def Known (i : List Nat) (chunks : Chunks) (v : Nat → Bool) (k : Nat) : Prop :=
  ∀ j, j < k → (atId i chunks j).Holds v

private def fetch (i : List Nat) (chunks : Chunks) (k j : Nat) : Clause :=
  if j < k then atId i chunks j else Fleet107.taut

private theorem fetch_holds {i : List Nat} {k : Nat} {chunks : Chunks} {v : Nat → Bool}
    (h : Known i chunks v k) (j : Nat) : (fetch i chunks k j).Holds v := by
  unfold fetch
  split
  · exact h j (by assumption)
  · exact Fleet107.holds_taut v

private def chain (i : List Nat) (chunks : Chunks) (k : Nat) : Nat → Nat → Clause → Clause
  | 0, _, c => c
  | n + 1, z, c =>
    chain i chunks k n (z >>> 14) (combine c (fetch i chunks k (z &&& 16383)))

private theorem chain_holds {i : List Nat} {k : Nat} {chunks : Chunks} {v : Nat → Bool}
    (h : Known i chunks v k) (n z : Nat) (c : Clause) (hc : c.Holds v) :
    (chain i chunks k n z c).Holds v := by
  induction n generalizing z c with
  | zero => exact hc
  | succ n ih =>
    rw [chain]
    exact ih _ _ (combine_holds hc (fetch_holds h _))

private def result (i : List Nat) (chunks : Chunks) (k z : Nat) : Clause :=
  chain i chunks k ((z >>> 14) &&& 511) (z >>> 23) (fetch i chunks k (z &&& 16383))

def checks (i : List Nat) (chunks : Chunks) : Nat → List Nat → Bool
  | _, [] => true
  | k, z :: zs => decide (result i chunks k z = atId i chunks k) && checks i chunks (k + 1) zs

private theorem extend_known {v : Nat → Bool} {i : List Nat} {k : Nat} {chunks : Chunks} {zs : List Nat}
    (h : Known i chunks v k) (ok : checks i chunks k zs = true) :
    Known i chunks v (k + zs.length) := by
  induction zs generalizing k with
  | nil => exact h
  | cons z zs ih =>
    simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hk : Known i chunks v (k + 1) := by
      intro j hj
      by_cases lt : j < k
      · exact h j lt
      · have eq : j = k := by omega
        rw [eq, ← ok.1]
        unfold result
        exact chain_holds h _ _ _ (fetch_holds h _)
    have eq : k + (z :: zs).length = k + 1 + zs.length := by
      rw [List.length_cons]
      omega
    rw [eq]
    exact ih hk ok.2

def Certified (i : List Nat) (chunks : Chunks) (k : Nat) : Prop :=
  ∀ v : Nat → Bool, E107Optimized.LazyResolution.Valid v (basis i) → Known i chunks v k

theorem start (i : List Nat) (chunks : Chunks) : Certified i chunks 9552 := by
  intro v hd j hj
  unfold atId
  rw [if_pos hj]
  exact E107Optimized.LazyResolution.holds_read hd j

theorem extend {i : List Nat} {k : Nat} {chunks : Chunks} {zs : List Nat}
    (h : Certified i chunks k) (ok : checks i chunks k zs = true) :
    Certified i chunks (k + zs.length) := by
  intro v hd
  exact extend_known (h v hd) ok

theorem finalize {i : List Nat} {k : Nat} {chunks : Chunks}
    (h : Certified i chunks (k + 1)) (zero : atId i chunks k = Fleet107.empty) :
    (∀ v : Nat → Bool, ¬ Fleet107.Valid v (OMA.E107TraceSolver.caseDB selectedBase i)) := by
  intro v hd
  have valid : E107Optimized.LazyResolution.Valid v (basis i) :=
    valid_of_reader_case hd packedRows_eq
  have bad := h v valid k (Nat.lt_succ_self k)
  rw [zero] at bad
  exact Fleet107.no_empty bad

end E107SupportA639

namespace E107SupportA639

open OMA.E107CompactProof OMA.E107TraceSolver

def covers (units : List Nat) (i : Nat) : Bool :=
  units.all (fun lit => (E107Copy91.unitsAt i).contains lit)

def coversAll (units rows : List Nat) : Bool :=
  rows.all (covers units)

private theorem restrictValid {v : Nat → Bool} {base : Array Fleet107.Clause}
    {xs ys : List Nat} (sub : ∀ lit ∈ xs, lit ∈ ys)
    (h : Fleet107.Valid v (caseDB base ys)) : Fleet107.Valid v (caseDB base xs) := by
  intro c hc
  apply h c
  simp only [caseDB, Array.mem_append, List.mem_toArray, List.mem_map] at hc ⊢
  rcases hc with hb | ⟨lit, hlit, heq⟩
  · exact Or.inl hb
  · exact Or.inr ⟨lit, sub lit hlit, heq⟩

theorem transfer (units : List Nat)
    (refuted : ∀ v : Nat → Bool, ¬ Fleet107.Valid v (caseDB selectedBase units))
    (i : Nat) (checked : covers units i = true) : E107Copy91.Refuted i := by
  intro v h
  apply refuted v
  refine restrictValid ?_ h
  intro lit hlit
  unfold covers at checked
  exact List.contains_iff_mem.mp (List.all_eq_true.mp checked lit hlit)

theorem lift (units : List Nat)
    (refuted : ∀ v : Nat → Bool, ¬ Fleet107.Valid v (caseDB selectedBase units))
    (rows : List Nat) (checked : coversAll units rows = true) :
    ∀ i ∈ rows, E107Copy91.Refuted i := by
  intro i hi
  unfold coversAll at checked
  exact transfer units refuted i (List.all_eq_true.mp checked i hi)

end E107SupportA639
