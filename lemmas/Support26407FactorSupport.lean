prelude
import Support26407PackingOptimality
import Support26407PackingFloor
import Support26407ForestPhysical

/-! Project the ordinary support laws onto the unused anchors of any core. -/
namespace Support26407FactorSupport
open Support26407PackingLedger Support26407ForestPhysical Repeated41TailRows

/-- The actual support is partitioned into the known core and distinct outside
vertices. Ordinary divisors have a unique supplier and five is supplied by
the binary exceptional factor. -/
structure Laws (V K out : List Nat) : Prop where
  nodup : V.Nodup
  parts : V.Perm (K ++ out)
  child : ∀ p ∈ V, ∀ t, PrimeDivisors t → t ≠ 2 → t ≠ 41 → t ∣ p+1 → t ∈ V
  unique : ∀ t ∈ V, ∀ p ∈ V, ∀ r ∈ V, t ∣ p+1 → t ∣ r+1 → p=r
  blockedFive : ∀ p ∈ V, ¬ 5 ∣ p+1

theorem mem_unused {t : Nat} {K : List Nat} :
    t ∈ unusedAnchors K ↔ t ∈ K ∧ t ≠ 5 ∧ ∀ r ∈ K, ¬ t ∣ r+1 := by
  change t ∈ (K.filter (fun q => decide (q ≠ 5) &&
    K.all (fun p => decide ((p+1)%q ≠ 0)))).mergeSort _ ↔ _
  rw [List.mem_mergeSort, List.mem_filter, Bool.and_eq_true_iff, List.all_eq_true]
  simp only [decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]

theorem core_mem {V K out : List Nat} (laws : Laws V K out) {t : Nat}
    (ht : t ∈ K) : t ∈ V := laws.parts.mem_iff.mpr (List.mem_append_left _ ht)

theorem outside_mem {V K out : List Nat} (laws : Laws V K out) {t : Nat}
    (ht : t ∈ out) : t ∈ V := laws.parts.mem_iff.mpr (List.mem_append_right _ ht)

theorem out_not_core {V K out : List Nat} (laws : Laws V K out) {p : Nat}
    (hp : p ∈ out) : p ∉ K := by
  intro hk
  have nd := laws.parts.nodup_iff.mp laws.nodup
  exact (List.nodup_append.mp nd).2.2 p hk p hp rfl

/-- Once an ordinary divisor is known to be inside the core, exclusivity
removes all already-supplied primes from consideration. -/
theorem core_divisor_unused {V K out : List Nat} (laws : Laws V K out)
    {p t : Nat} (hp : p ∈ out) (ht : t ∈ K) (dvd : t ∣ p+1) :
    t ∈ unusedAnchors K := by
  have pv := outside_mem laws hp
  refine mem_unused.mpr ⟨ht, ?_, ?_⟩
  · rintro rfl
    exact laws.blockedFive p pv dvd
  · intro r hr dr
    have eq := laws.unique t (core_mem laws ht) p pv r (core_mem laws hr) dvd dr
    exact out_not_core laws hp (eq ▸ hr)

/-- A leaf has no outside ordinary child. All ordinary prime factors of
its successor therefore belong to the true unused-anchor list. -/
theorem leaf_anchor {V K out : List Nat} (laws : Laws V K out) {p : Nat}
    (hp : p ∈ out) (leaf : ∀ t ∈ out, ¬ t ∣ p+1)
    (t : Nat) (prime : PrimeDivisors t) (ht : t ∣ p+1) (h2 : t ≠ 2) (h41 : t ≠ 41) :
    t ∈ unusedAnchors K := by
  have member := laws.child p (outside_mem laws hp) t prime h2 h41 ht
  rcases List.mem_append.mp (laws.parts.mem_iff.mp member) with inside | outside
  · exact core_divisor_unused laws hp inside ht
  · exact False.elim (leaf t outside ht)

private theorem head_chain {p : Nat} (cs : List (List Nat)) (mem : p ∈ heads cs) :
    ∃ later : List Nat, p :: later ∈ cs := by
  induction cs with
  | nil => simp [heads] at mem
  | cons c cs ih =>
    cases c with
    | nil =>
      obtain ⟨l,hl⟩ := ih mem
      exact ⟨l,List.mem_cons_of_mem _ hl⟩
    | cons q later =>
      rcases List.mem_cons.mp mem with eq | rest
      · subst q
        exact ⟨later,List.mem_cons_self ..⟩
      · obtain ⟨l,hl⟩ := ih rest
        exact ⟨l,List.mem_cons_of_mem _ hl⟩

/-- Every prime of a physically anchor-free leaf successor is 2 or 41. -/
theorem free_head_primes {V K out : List Nat} (laws : Laws V K out)
    {free : List (List Nat)} {paid : List (Nat × List Nat)}
    (physical : PhysicalChains out (unusedAnchors K) free paid)
    {q : Nat} (hq : q ∈ heads free) (t : Nat) (prime : PrimeDivisors t)
    (hd : t ∣ q+1) : t=2 ∨ t=41 := by
  obtain ⟨later,hc⟩ := head_chain free hq
  obtain ⟨r,l,eq,leaf,unused,_⟩ := physical.freePaths (q::later) hc
  cases eq
  have member : q ∈ out := physical.cover.mem_iff.mpr (List.mem_append_left _
    (List.mem_flatten.mpr ⟨q::later,hc,List.mem_cons_self ..⟩))
  by_cases h2 : t=2
  · exact Or.inl h2
  by_cases h41 : t=41
  · exact Or.inr h41
  exact False.elim (unused t (leaf_anchor laws member leaf t prime hd h2 h41) hd)

/-- A multiplier below every outside prime can have only unused ordinary
anchors as factors. This uses the actual successor it divides. -/
theorem small_multiplier_anchor {V K out : List Nat} (laws : Laws V K out)
    {p k M : Nat} (hp : p ∈ out) (edge : k ∣ p+1) (pos : 0 < k) (cut : k ≤ M)
    (floor : ∀ t ∈ out, M < t)
    (t : Nat) (prime : PrimeDivisors t) (ht : t ∣ k) (h2 : t ≠ 2) (h41 : t ≠ 41) :
    t ∈ unusedAnchors K := by
  have dv := Nat.dvd_trans ht edge
  have member := laws.child p (outside_mem laws hp) t prime h2 h41 dv
  rcases List.mem_append.mp (laws.parts.mem_iff.mp member) with inside | outside
  · exact core_divisor_unused laws hp inside dv
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_dvd pos ht) cut) (floor t outside))

/-- The cleared Euler balance gives the strict floor required in the
bounded-multiplier argument. -/
theorem multiplier_of_balance {V K out : List Nat} (laws : Laws V K out)
    {u v p k : Nat} (hu : 0 < u) (hv : 0 < v) (ordinaryPos : ∀ t ∈ V, 0 < t)
    (balance : (u+1)*(v+1)*Force8191Euler.eulerNum V = 2*u*v*V.prod)
    (hp : p ∈ out) (edge : k ∣ p+1) (pos : 0 < k)
    (cut : k ≤ Force8191Euler.eulerNum K / (2*K.prod - Force8191Euler.eulerNum K))
    (t : Nat) (prime : PrimeDivisors t) (ht : t ∣ k) (h2 : t ≠ 2) (h41 : t ≠ 41) :
    t ∈ unusedAnchors K :=
  small_multiplier_anchor laws hp edge pos cut
    (fun _ h => Support26407PackingFloor.outside_gt_floor hu hv V K out ordinaryPos laws.parts h balance)
    t prime ht h2 h41

#print axioms mem_unused
#print axioms leaf_anchor
#print axioms free_head_primes
#print axioms small_multiplier_anchor
#print axioms multiplier_of_balance
end Support26407FactorSupport
