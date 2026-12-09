prelude
import Support26407FactorForms
import Support26407PackingChains
import Support26407PhysicalMask

namespace Support26407ZeroMass
open Force8191Euler Support26407PackingMass Support26407PackingCosts Support26407PackingDP
open Support26407ForestPhysical Support26407ForestGeometry Support26407FactorSupport
open Support26407PackingLedger Support26407ChainGeometry Support26407DirectMasks Repeated41TailRows

def units (q : Nat) := ceilUnits (2*L) (q-1)

def filtered (roots : List Nat) (floor : Nat) (forbid : List Nat) :=
  roots.filter (fun q => decide (floor<q ∧ q∉forbid))

/-- The product selected by the observed bits equals the ordinary factor in
the leaf factorization. The bit at each position tests divisibility there. -/
theorem chosen_mask (A : List Nat) (q : Nat) :
    choose (Support26407ForestAnchors.mask A q) A = Support26407FactorForms.selected A (q+1) := by
  let f := fun p : Nat => (q+1)%p == 0
  have eq (xs : List Nat) : Support26407ForestAnchors.mask xs q =
      Support26407PhysicalMask.encode f xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [Support26407ForestAnchors.mask,Support26407PhysicalMask.encode,f,
        Nat.dvd_iff_mod_eq_zero,ih]
  rw [eq,Support26407PhysicalMask.choose_encode]
  rfl

private theorem heads_eq (cs : List (List Nat)) (ne : ∀ c∈cs, c ≠ []) :
    cs.map (fun c => c.headD 0) = heads cs := by
  induction cs with
  | nil => rfl
  | cons c xs ih =>
    have rest := ih (fun t ht => ne t (List.mem_cons_of_mem _ ht))
    cases c with
    | nil => exact False.elim (ne [] (List.mem_cons_self ..) rfl)
    | cons q _ => exact congrArg (q :: ·) rest

/-- Distinct actual keys use each catalogue entry at most once. The right
side charges the entire catalogue, including entries absent from the family. -/
theorem sum_le_catalogue {α : Type} (key : α → Nat) (w : α → Nat) (u : Nat → Nat)
    (xs : List α) (roots : List Nat) (D : Nat) (nd : (xs.map key).Nodup)
    (inside : ∀ x∈xs, key x ∈ roots) (cap : ∀ x∈xs, w x ≤ u (key x)*D) :
    (xs.map w).sum ≤ (roots.map u).sum * D := by
  induction xs generalizing roots with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
    have hx := inside x (List.mem_cons_self ..)
    have rest := ih (roots.erase (key x)) distinct (by
      intro t ht
      have ne : key t ≠ key x := fun h => fresh (h ▸ List.mem_map_of_mem ht)
      exact (List.mem_erase_of_ne ne).mpr (inside t (List.mem_cons_of_mem _ ht)))
      (fun t ht => cap t (List.mem_cons_of_mem _ ht))
    rw [((List.perm_cons_erase hx).map u).sum_nat]
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (cap x (List.mem_cons_self ..)) rest

private theorem free_budget {V K out : List Nat} (laws : Laws V K out)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    {free : List (List Nat)} {paid : List (Nat × List Nat)}
    (physical : PhysicalChains out (unusedAnchors K) free paid)
    (roots : List Nat) (floor : Nat) (forbid : List Nat)
    (outside : ∀ q∈out, floor<q ∧ q∉forbid)
    (listed : ∀ q a b : Nat, 0<a → a≤52 → b<10 → q+1=2^a*41^b → floor<q →
      PrimeDivisors q → q∈roots) :
    mass (cost out) free.flatten ≤ (1217+((filtered roots floor forbid).map units).sum)*denominator out := by
  obtain ⟨coords,rep,remainder⟩ := Support26407FactorForms.free_tail laws physical ordinary
  let group := free.filter (Support26407FreeApplication.inBox coords)
  let key := fun c : List Nat => c.headD 0
  have sub : group.Sublist free := List.filter_sublist
  have distinct := (List.nodup_append.mp (laws.parts.nodup_iff.mp laws.nodup)).2.1
  have nf := (List.nodup_append.mp (physical.cover.nodup_iff.mp distinct)).1
  have nheads := (heads_sublist free).nodup nf
  have nd : (group.map key).Nodup := by
    apply (sub.map key).nodup
    change (free.map (fun c => c.headD 0)).Nodup
    rw [heads_eq]
    · exact nheads
    · intro c hc
      obtain ⟨q,tail,rfl,_,_,_⟩ := physical.freePaths c hc
      simp
  have cells (c : List Nat) (hc : c ∈ group) :
      key c ∈ filtered roots floor forbid ∧ mass (cost out) c ≤ units (key c)*denominator out := by
    have hf := sub.subset hc
    obtain ⟨q,tail,rfl,_,_,steps⟩ := free_supplier physical hf
    have inside : q::tail ⊆ out := fun _ h => physical.cover.mem_iff.mpr (List.mem_append_left _
      (List.mem_flatten.mpr ⟨_,hf,h⟩))
    have hq := inside (List.mem_cons_self ..)
    obtain ⟨prime,h2,_⟩ := ordinary q (outside_mem laws hq)
    have form := rep q (mem_heads free hf)
    have ha : 0 < (coords q).1 := by
      apply Support26407FactorForms.binary_positive (t:=1) (by
        have odd := Support26407FactorForms.odd_prime prime h2
        omega : (q+1)%2=0) (by decide)
      simpa using form
    have box : (coords q).1 ≤ 52 ∧ (coords q).2 < 10 := by
      exact of_decide_eq_true (List.mem_filter.mp hc).2
    have bounds := outside q hq
    exact ⟨List.mem_filter.mpr ⟨listed q _ _ ha box.1 box.2 form bounds.1 prime, decide_eq_true bounds⟩,
      unrestricted prime.1 inside steps⟩
  have finite := sum_le_catalogue key (mass (cost out)) units group _ (denominator out) nd
    (fun c hc => (cells c hc).1) (fun c hc => (cells c hc).2)
  rw [Support26407FreePhysical.mass_flatten] at finite
  rw [Nat.add_mul]
  exact Nat.le_trans remainder (Nat.le_trans (Nat.add_le_add_right finite _) (Nat.le_of_eq (Nat.add_comm ..)))

/-- A floor-filtered catalogue pays for all finite free roots; additive anchor
prices pay for the disjoint occupied masks at all exponents. -/
theorem total {V K out : List Nat} (laws : Laws V K out)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (simple : ∀ p∈V, ∀ t∈V, ¬t*t ∣ p+1)
    (prices freeRoots : List Nat) (floor : Nat) (forbid : List Nat)
    (outside : ∀ q∈out, floor<q ∧ q∉forbid)
    (listed : ∀ q a b : Nat, 0<a → a≤52 → b<10 → q+1=2^a*41^b → floor<q →
      PrimeDivisors q → q∈freeRoots)
    (priced : ∀ s : Nat, s≠0 → s &&& (2^(unusedAnchors K).length-1)=s → ∀ q a b : Nat,
      0<a → q+1=2^a*41^b*(choose s (unusedAnchors K)).prod → floor<q → q∉forbid →
      PrimeDivisors q → units q ≤ charges prices s) :
    mass (cost out) out ≤ (1217+((filtered freeRoots floor forbid).map units).sum+
      charges prices (2^(unusedAnchors K).length-1))*denominator out := by
  have entire (t : Nat) (ht : t ∈ out ++ unusedAnchors K) : t ∈ V := by
    rcases List.mem_append.mp ht with o | k
    · exact outside_mem laws o
    · exact core_mem laws (mem_unused.mp k).1
  have primes (t : Nat) (ht : t ∈ out) := ordinary t (outside_mem laws ht)
  obtain ⟨free,paid,physical⟩ := partition_accounts out (unusedAnchors K)
    (List.nodup_append.mp (laws.parts.nodup_iff.mp laws.nodup)).2.1
    (fun t ht => Support26407FactorForms.odd_prime (primes t ht).1 (primes t ht).2.1)
    (fun t ht => (primes t ht).1.1) (fun t ht p hp r hr =>
      laws.unique t (entire t ht) p (outside_mem laws hp) r (outside_mem laws hr))
  have freeCap := free_budget laws ordinary physical freeRoots floor forbid outside listed
  have tagged (pair : Nat × List Nat) (hc : pair ∈ paid) :
      mass (cost out) pair.2 ≤ charges prices pair.1 * denominator out := by
    obtain ⟨q,tail,shape,mask,leaf,steps⟩ := labelled_supplier physical hc
    have inside : q::tail ⊆ out := fun _ h => physical.cover.mem_iff.mpr (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨pair,hc,shape ▸ h⟩))
    have mem := inside (List.mem_cons_self ..)
    obtain ⟨a,b,ha,form⟩ := Support26407FactorForms.leaf_form laws ordinary simple mem leaf
    have labels := physical.contained pair.1 (List.mem_map_of_mem hc)
    have chosen := chosen_mask (unusedAnchors K) q
    rw [← mask] at chosen
    rw [← chosen] at form
    have rate := priced pair.1 labels.1 labels.2 q a b ha form (outside q mem).1
      (outside q mem).2 (primes q mem).1
    rw [shape]
    exact Nat.le_trans (unrestricted (primes q mem).1.1 inside steps) (Nat.mul_le_mul_right _ rate)
  have paidCap := Support26407PackingChains.labelled_mass_le (cost out) (charges prices)
    (denominator out) paid tagged
  let full := 2^(unusedAnchors K).length-1
  have packed := packing_le_charge (bound:=full) (prices:=prices) (weight:=charges prices)
    (fun _ _ _ => Nat.le_refl _) (Nat.le_refl full) _ physical.contained physical.disjoint
  change (out.map (cost out)).sum ≤ _
  rw [(physical.cover.map (cost out)).sum_nat]
  change mass (cost out) (free.flatten ++ paid.flatMap Prod.snd) ≤ _
  rw [show mass (cost out) (free.flatten ++ paid.flatMap Prod.snd) =
    mass (cost out) free.flatten + mass (cost out) (paid.flatMap Prod.snd) by simp [mass],Nat.add_mul]
  exact Nat.add_le_add freeCap (Nat.le_trans paidCap (Nat.mul_le_mul_right _ packed))

#print axioms chosen_mask
#print axioms sum_le_catalogue
#print axioms total
end Support26407ZeroMass
