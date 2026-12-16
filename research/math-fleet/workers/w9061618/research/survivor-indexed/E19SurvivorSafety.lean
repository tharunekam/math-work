import E19SurvivorRouter
import E19SurvivorPruning
import E19CensusBound
import E19PaletteTransport

namespace E19SurvivorSafety
open E19AutomaticExtension E19LayerWitness E19CensusInduction E19Unordered
open E19IndexedCensus E19SurvivorRouter
abbrev overlap (m n : Nat) : Prop := m &&& n ≠ 0

def SafePrefix (old : List Nat) : Prop :=
  ∀ future : List Nat, Legal (future ++ old) → E19PaletteTransport.Colorable 5 (future ++ old)

def Alternative (bank : Bank) (rows : List Nat) : Prop :=
  SafePrefix rows ∨ ∃ p ∈ bank.rows, Equivalent 12 rows p

private theorem fold_mono (rows : List Nat) (a b : Nat) (ab : a ≤ b) :
    rows.foldl (fun n m => max n (points m).length) a ≤
    rows.foldl (fun n m => max n (points m).length) b := by
  induction rows generalizing a b with
  | nil => exact ab
  | cons m rest ih =>
    apply ih
    exact Nat.max_le.mpr ⟨Nat.le_trans ab (Nat.le_max_left _ _),Nat.le_max_right _ _⟩

private theorem fold_starts (rows : List Nat) (n : Nat) :
    n ≤ rows.foldl (fun a m => max a (points m).length) n := by
  induction rows generalizing n with
  | nil => exact Nat.le_refl _
  | cons m rest ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem minimum_extension (future old : List Nat) : minimum old ≤ minimum (future ++ old) := by
  simp only [minimum, List.foldl_append]
  exact fold_mono old _ _ (fold_starts future 3)

private theorem allowed_sizes {future old : List Nat} (legal : Legal (future ++ old)) :
    ∀ m ∈ future, minimum old ≤ (points m).length ∧ (points m).length < 6 := by
  induction future with
  | nil => simp
  | cons m tail ih =>
    cases legal with
    | extend previous _ _ lower upper _ =>
      intro x hx
      rcases List.mem_cons.mp hx with eq | rest
      · subst x
        exact ⟨Nat.le_trans (minimum_extension tail old) lower,upper⟩
      · exact ih previous x rest

private theorem charge_mono_small {a b : Nat} (three : 3 ≤ a) (le : a ≤ b) (short : b < 6) :
    charge a ≤ charge b := by
  have aa : a = 3 ∨ a = 4 ∨ a = 5 := by omega
  have bb : b = 3 ∨ b = 4 ∨ b = 5 := by omega
  rcases aa with h|h|h <;> rcases bb with j|j|j <;> subst a <;> subst b <;>
    first | decide | omega

private theorem charge_positive {old : List Nat} (fit : minimum old < 6) :
    0 < charge (minimum old) := by
  have three := E19CensusBound.minimum_three old
  have h : minimum old = 3 ∨ minimum old = 4 ∨ minimum old = 5 := by omega
  rcases h with j|j|j <;> rw [j] <;> decide

private theorem loss_append (future old : List Nat) :
    loss (future ++ old) = (future.map (fun m => charge (points m).length)).sum + loss old := by
  induction future with
  | nil => simp [loss]
  | cons m rest ih =>
    change charge (points m).length + loss (rest ++ old) =
      (charge (points m).length + (rest.map (fun q => charge (points q).length)).sum) + loss old
    rw [ih, Nat.add_assoc]

/-- The loss and length of the actual original family bound every extension,
including future rows whose old representative was obtained by a site isomorphism. -/
theorem extension_length {future old : List Nat} (legal : Legal (future ++ old)) :
    future.length ≤ cap old := by
  cases future with
  | nil => exact Nat.zero_le _
  | cons m rest =>
    let future := m :: rest
    have all := allowed_sizes legal
    have first := all m List.mem_cons_self
    have fit : minimum old < 6 := Nat.lt_of_le_of_lt first.1 first.2
    have minimumSize := E19CensusBound.minimum_three old
    have costBound := (E19CensusBound.profile legal).2
    rw [loss_append] at costBound
    have maxLoss := E19SurvivorPruning.room_of_loss (fun q => charge (points q).length)
      future (charge (minimum old)) (loss old) (charge_positive fit)
      (fun q h => charge_mono_small minimumSize (all q h).1 (all q h).2) (by omega)
    have maxLength := E19CensusBound.length_le_eleven legal
    simp only [List.length_append] at maxLength
    have len : future.length ≤ 11 - old.length := by
      change (m :: rest).length ≤ 11 - old.length
      omega
    change future.length ≤ cap old
    unfold cap
    rw [Nat.min_def]
    split <;> assumption

private theorem packed_colors {p : List Nat} {k code : Nat} (pos : 0 < k)
    (ok : E19Packed.Fast.scan k (E19PaletteDecision.decode p code) (fun _ => 0) = true) :
    E19PaletteTransport.Colorable k p := by
  obtain ⟨bounds,conflicts⟩ := E19Packed.Fast.scan_spec k _ _ ok
  refine ⟨fun m => ⟨E19PaletteDecision.assigned p code m % k,Nat.mod_lt _ pos⟩,?_⟩
  intro x hx y hy ne cross equal
  have a := E19PaletteDecision.assigned_mem p code x hx
  have b := E19PaletteDecision.assigned_mem p code y hy
  have eq := congrArg Fin.val equal
  change E19PaletteDecision.assigned p code x % k = E19PaletteDecision.assigned p code y % k at eq
  rw [Nat.mod_eq_of_lt (bounds _ a).1,Nat.mod_eq_of_lt (bounds _ b).1] at eq
  exact cross (conflicts _ a _ b eq ne)

private theorem from_fin {k rows} (h : E19PaletteTransport.Colorable k rows) :
    E19SurvivorPruning.Colorable overlap rows k := by
  obtain ⟨c,proper⟩ := h
  exact ⟨fun x => (c x).val,fun x _ => (c x).isLt,
    fun x hx y hy ne edge eq => proper x hx y hy ne edge (Fin.ext eq)⟩

private theorem to_five {rows} (h : E19SurvivorPruning.Colorable overlap rows 5) :
    E19PaletteTransport.Colorable 5 rows := by
  obtain ⟨c,bound,proper⟩ := h
  refine ⟨fun x => ⟨c x % 5,Nat.mod_lt _ (by decide)⟩,?_⟩
  intro x hx y hy ne edge equal
  have eq := congrArg Fin.val equal
  change c x % 5 = c y % 5 at eq
  rw [Nat.mod_eq_of_lt (bound x hx),Nat.mod_eq_of_lt (bound y hy)] at eq
  exact proper x hx y hy ne edge eq

theorem cut_is_safe {p old : List Nat} {k code : Nat}
    (original : Legal old) (distinct : old.Nodup) (isom : Equivalent 12 old p)
    (ok : allowsCut p k code = true) : SafePrefix old := by
  simp only [allowsCut,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨pos,room,modelND⟩,accepted⟩ := ok
  have sizes := E19CensusInvariants.size_multiset isom distinct modelND original.bounds
  obtain ⟨sameMin,sameLoss⟩ := E19CensusInvariants.numerical_budgets sizes
  have sameLength : old.length = p.length := by simpa using sizes.length_eq
  have sameCap : cap old = cap p := by simp only [cap,sameLength,sameMin,sameLoss]
  have colors := E19PaletteTransport.coloring_of_equivalent isom (packed_colors pos accepted)
  intro future extended
  exact to_five (E19SurvivorPruning.safe_capacity (from_fin colors) future (extension_length extended)
    (by simpa only [sameCap] using room))

theorem safe_cons {old : List Nat} (safe : SafePrefix old) (m : Nat) : SafePrefix (m :: old) := by
  intro future legal
  have h := safe (future ++ [m]) (by simpa [List.append_assoc] using legal)
  simpa [List.append_assoc] using h

/-- One actual census transition preserves the alternative for arbitrary inputs.
A single pruning witness discharges every future branch of the input family. -/
theorem advance {source active next : Bank} (route : Routed source active)
    (step : Transition active next) {m : Nat} {old : List Nat}
    (known : Alternative source old) (legal : Legal (m :: old)) (nd : (m :: old).Nodup) :
    Alternative next (m :: old) := by
  rcases known with safe | previous
  · exact Or.inl (safe_cons safe m)
  · have distinct := (List.nodup_cons.mp nd).2
    rcases applyLayer route step previous legal distinct with cut | retained
    · obtain ⟨p,_,isom,k,code,ok⟩ := cut
      have before : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      exact Or.inl (safe_cons (cut_is_safe before distinct isom ok) m)
    · exact Or.inr retained

theorem classify {bank : Bank} {rows : List Nat} (known : Alternative bank rows)
    (legal : Legal rows) (colors : E19PaletteJoin.CoveredList bank.rows) :
    E19PaletteTransport.Classified rows := by
  rcases known with safe | retained
  · exact Or.inr (Or.inl (safe [] legal))
  · exact E19PaletteTransport.classify_from_catalog colors retained

end E19SurvivorSafety
#print axioms E19SurvivorSafety.minimum_extension
#print axioms E19SurvivorSafety.extension_length
#print axioms E19SurvivorSafety.cut_is_safe
#print axioms E19SurvivorSafety.safe_cons
#print axioms E19SurvivorSafety.advance
#print axioms E19SurvivorSafety.classify
