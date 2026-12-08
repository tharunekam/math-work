prelude
import Support26407ForestPartition
import Support26407ForestChildren
import Support26407ForestAnchors

namespace Support26407ForestPhysical
open Support26407ForestPartition Support26407ForestChildren
open Support26407ForestAnchors

/-- Actual arithmetic suppliers, starting at a leaf and read upwards. -/
def SupplierPath : Nat → List Nat → Prop
  | _, [] => True
  | q, p :: later => (∃ k, 2 ≤ k ∧ p = k*q-1) ∧ SupplierPath p later

def heads : List (List Nat) → List Nat
  | [] => []
  | []::cs => heads cs
  | (p::_)::cs => p::heads cs

theorem heads_sublist (cs : List (List Nat)) : (heads cs).Sublist cs.flatten := by
  induction cs with
  | nil => exact List.Sublist.refl _
  | cons c cs ih =>
    cases c with
    | nil => exact ih
    | cons p ps => exact List.Sublist.cons_cons _ (ih.trans (List.sublist_append_right ps cs.flatten))

private theorem arithmetic_steps (outside : List Nat) (odd : ∀ p ∈ outside, p%2=1)
    (large : ∀ p ∈ outside, 1<p) (q : Nat) (later : List Nat)
    (inside : q::later ⊆ outside) (chosen : ChosenSteps (child outside) q later) :
    SupplierPath q later := by
  induction later generalizing q with
  | nil => trivial
  | cons p ps ih =>
    have step := multiplier (inside (List.mem_cons_of_mem _ (List.mem_cons_self ..))) odd large chosen.1
    exact ⟨step.2, ih p (fun _ ht => inside (List.mem_cons_of_mem _ ht)) chosen.2⟩

/-- The leaf partition and the disjoint anchor masks follow from ordinary
supplier uniqueness. The hypothesis on q may be applied either to an outside
ordinary prime or to one of the known anchors. -/
theorem partition_actual (outside anchors : List Nat) (nd : outside.Nodup)
    (odd : ∀ p ∈ outside, p%2=1) (large : ∀ p ∈ outside, 1<p)
    (unique : ∀ q ∈ outside ++ anchors, ∀ p ∈ outside, ∀ r ∈ outside,
      q ∣ p+1 → q ∣ r+1 → p=r) :
    ∃ chains : List (List Nat), outside.Perm chains.flatten ∧
      (∀ c ∈ chains, ∃ q later, c=q::later ∧
        (∀ t ∈ outside, ¬t ∣ q+1) ∧ SupplierPath q later) ∧
      ((heads chains).map (mask anchors)).Pairwise (fun s t => s &&& t = 0) := by
  obtain ⟨cs, perm, paths⟩ := partition outside (child outside) nd
    (fun p hp q eq => ⟨member eq, (multiplier hp odd large eq).1⟩)
    (fun p hp r hr q hpq hrq => injective hp hr
      (fun t ht => unique t (List.mem_append_left _ ht)) hpq hrq)
  have leafIn : heads cs ⊆ outside := fun _ ht =>
    perm.mem_iff.mpr ((heads_sublist cs).subset ht)
  refine ⟨cs, perm, ?_, leaves_pairwise anchors (heads cs)
    ((heads_sublist cs).nodup (perm.nodup_iff.mp nd))
    (fun t ht p hp r hr => unique t (List.mem_append_right _ ht) p (leafIn hp) r (leafIn hr))⟩
  intro c hc
  obtain ⟨q,later,rfl,leaf,steps⟩ := paths c hc
  have inside : q::later ⊆ outside := fun p hp =>
    perm.mem_iff.mpr (List.mem_flatten.mpr ⟨q::later,hc,hp⟩)
  exact ⟨q,later,rfl,(leaf_iff outside q).mp leaf,arithmetic_steps outside odd large q later inside steps⟩


/-- The data needed to charge anchor-free chains together and each nonzero
anchor mask separately. The free account is the flat list `freeChains.flatten`. -/
structure PhysicalChains (outside anchors : List Nat) (freeChains : List (List Nat))
    (labelled : List (Nat × List Nat)) : Prop where
  cover : outside.Perm (freeChains.flatten ++ labelled.flatMap Prod.snd)
  freePaths : ∀ c ∈ freeChains, ∃ q later, c = q :: later ∧
    (∀ t ∈ outside, ¬ t ∣ q + 1) ∧ (∀ t ∈ anchors, ¬ t ∣ q + 1) ∧ SupplierPath q later
  labelledPaths : ∀ pair ∈ labelled, ∃ q later, pair.2 = q :: later ∧
    pair.1 = mask anchors q ∧ (∀ t ∈ outside, ¬ t ∣ q + 1) ∧ SupplierPath q later
  contained : ∀ s ∈ labelled.map Prod.fst, s ≠ 0 ∧ s &&& (2^anchors.length - 1) = s
  disjoint : (labelled.map Prod.fst).Pairwise (fun s t => s &&& t = 0)

private def chainMask (anchors : List Nat) : List Nat → Nat
  | [] => 0
  | q :: _ => mask anchors q

private theorem masks_of_heads (anchors : List Nat) (chains : List (List Nat))
    (nonempty : ∀ c ∈ chains, c ≠ []) :
    chains.map (chainMask anchors) = (heads chains).map (mask anchors) := by
  induction chains with
  | nil => rfl
  | cons c cs ih =>
    have rest := ih (fun d hd => nonempty d (List.mem_cons_of_mem _ hd))
    cases c with
    | nil => exact False.elim (nonempty [] (List.mem_cons_self ..) rfl)
    | cons q later => exact congrArg (List.cons (mask anchors q)) rest

/-- Split a physical forest at its actual leaf masks. Both classes retain
their leaf-to-top paths, and the nonzero labels stay in their original order. -/
theorem partition_accounts (outside anchors : List Nat) (nd : outside.Nodup)
    (odd : ∀ p ∈ outside, p%2=1) (large : ∀ p ∈ outside, 1<p)
    (unique : ∀ q ∈ outside ++ anchors, ∀ p ∈ outside, ∀ r ∈ outside,
      q ∣ p+1 → q ∣ r+1 → p=r) :
    ∃ freeChains labelled, PhysicalChains outside anchors freeChains labelled := by
  obtain ⟨cs, perm, paths, separated⟩ := partition_actual outside anchors nd odd large unique
  let zero (c : List Nat) := decide (chainMask anchors c = 0)
  let free := cs.filter zero
  let paid := cs.filter (fun c => !(zero c))
  let typeChain (c : List Nat) := (chainMask anchors c, c)
  let labelled := paid.map typeChain
  have allPaths (c : List Nat) (hc : c ∈ cs) : c ≠ [] := by
    obtain ⟨q, later, rfl, _, _⟩ := paths c hc
    simp
  have paidMasks : labelled.map Prod.fst = paid.map (chainMask anchors) := by
    simp [labelled, typeChain, List.map_map, Function.comp_def]
  have paidVertices : labelled.flatMap Prod.snd = paid.flatten := by
    simp [labelled, typeChain, List.flatMap_map]
  have positive (c : List Nat) (hc : c ∈ paid) : chainMask anchors c ≠ 0 := by
    have h := (List.mem_filter.mp hc).2
    simpa [zero] using h
  refine ⟨free, labelled, ?_, ?_, ?_, ?_, ?_⟩
  · have order : (free ++ paid).Perm cs := List.filter_append_perm zero cs
    have both := perm.trans order.flatten.symm
    rwa [paidVertices, ← List.flatten_append]
  · intro c hc
    obtain ⟨mem, freeMask⟩ := List.mem_filter.mp hc
    obtain ⟨q, later, rfl, leaf, edges⟩ := paths c mem
    have hq : mask anchors q = 0 := of_decide_eq_true freeMask
    exact ⟨q, later, rfl, leaf, (zero_iff anchors q).mp hq, edges⟩
  · intro pair hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    obtain ⟨q, later, rfl, leaf, edges⟩ := paths c (List.mem_filter.mp hc).1
    exact ⟨q, later, rfl, rfl, leaf, edges⟩
  · intro s hs
    rw [paidMasks] at hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    obtain ⟨q, later, rfl, _, _⟩ := paths c (List.mem_filter.mp hc).1
    exact ⟨positive _ hc, Support26407ForestAnchors.contained anchors q⟩
  · rw [paidMasks]
    rw [← masks_of_heads anchors cs allPaths] at separated
    exact separated.sublist (List.filter_sublist.map (chainMask anchors))

#print axioms partition_accounts
#print axioms heads_sublist
#print axioms partition_actual
end Support26407ForestPhysical
