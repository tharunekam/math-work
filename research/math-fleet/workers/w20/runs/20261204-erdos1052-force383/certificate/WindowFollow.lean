import Mathlib

/- Requires WindowSweep and WindowRowFacts. This purely finite lemma follows
   the fixed subset selected by an arbitrary Boolean row predicate. -/

namespace FleetCertificate

def windowPickedProd {α : Type*} [Monoid α] (yes : WindowRow → Bool)
    (f : WindowRow → α) (rs : List WindowRow) : α := ((rs.filter yes).map f).prod

def windowPickedDyadic (yes : WindowRow → Bool) (rs : List WindowRow) : ℕ :=
  ((rs.filter yes).map (fun r => r.choice.dyadicExponent)).sum

def windowPickedValues (yes : WindowRow → Bool) (rs : List WindowRow) : List ℕ :=
  (rs.filter yes).map (fun r => r.choice.value)

theorem windowPickedGain_bound (yes : WindowRow → Bool) (rs : List WindowRow)
    (positive : ∀ r ∈ rs, 0 ≤ r.gain) :
    0 ≤ windowPickedProd yes WindowRow.gain rs ∧
      windowPickedProd yes WindowRow.gain rs ≤ (rs.map (fun r => max 1 r.gain)).prod := by
  induction rs with
  | nil => simp [windowPickedProd]
  | cons a as ih =>
    have nn := positive a List.mem_cons_self
    obtain ⟨tail,ub⟩ := ih (fun r hr => positive r (List.mem_cons_of_mem _ hr))
    cases hit : yes a with
    | false =>
      have bigger : windowPickedProd yes WindowRow.gain as ≤
          max 1 a.gain * (as.map (fun r => max 1 r.gain)).prod := by
        calc
          _ ≤ (as.map (fun r => max 1 r.gain)).prod := ub
          _ = 1 * (as.map (fun r => max 1 r.gain)).prod := by rw [one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (tail.trans ub)
      simpa [windowPickedProd,hit] using And.intro tail bigger
    | true =>
      have bigger := mul_le_mul (le_max_right (1:ℚ) a.gain) ub tail
        (zero_le_one.trans (le_max_left (1:ℚ) a.gain))
      simpa [windowPickedProd,hit] using And.intro (mul_nonneg nn tail) bigger

theorem windowPickedEuler (yes : WindowRow → Bool) (rs : List WindowRow) :
    windowPickedProd yes (fun r => r.choice.value) rs ≤
      windowPickedProd yes (fun r => r.choice.value+1) rs := by
  induction rs with
  | nil => simp [windowPickedProd]
  | cons a as ih =>
    cases hit : yes a with
    | false => simpa [windowPickedProd,hit] using ih
    | true =>
      simpa [windowPickedProd,hit] using Nat.mul_le_mul (Nat.le_succ a.choice.value) ih

/-- Each field states how the unprocessed choices would complete the actual
    subset. This avoids a separate invariant for the cardinality or the order
    of already-erased elements. -/
structure WindowPath (yes : WindowRow → Bool) (need : ℚ)
    (finalList : List ℕ) (finalDyadic finalRemaining : ℕ)
    (rs : List WindowRow) (acc : WindowAcc) : Prop where
  valid : windowSuffixValid rs
  gain_nonneg : ∀ r ∈ rs, 0 ≤ r.gain
  cost_pos : ∀ r ∈ rs, yes r = true → 0 < r.choice.oddPart
  cap_nonneg : 0 ≤ acc.cap
  price : need < acc.cap * windowPickedProd yes WindowRow.gain rs
  abundance : acc.abundanceDen * windowPickedProd yes (fun r => r.choice.value+1) rs <
    acc.abundanceNum * windowPickedProd yes (fun r => r.choice.value) rs
  remaining : acc.remaining = windowPickedProd yes (fun r => r.choice.oddPart) rs * finalRemaining
  dyadic : acc.dyadic + windowPickedDyadic yes rs = finalDyadic
  selected : (windowPickedValues yes rs).reverse ++ acc.selected = finalList

theorem WindowPath.keep {yes need finalList finalDyadic finalRemaining rs acc}
    (path : WindowPath yes need finalList finalDyadic finalRemaining rs acc) :
    windowPrune need rs acc = false := by
  have bound := (windowPickedGain_bound yes rs path.gain_nonneg).2
  rw [← windowSuffixBound_eq rs path.valid] at bound
  have strict := path.price.trans_le (mul_le_mul_of_nonneg_left bound path.cap_nonneg)
  cases rs with
  | nil => exact decide_eq_false (not_lt.mpr strict.le)
  | cons r rows => exact decide_eq_false (not_lt.mpr strict.le)

theorem WindowPath.next {yes need finalList finalDyadic finalRemaining r rs acc}
    (path : WindowPath yes need finalList finalDyadic finalRemaining (r::rs) acc) :
    WindowPath yes need finalList finalDyadic finalRemaining rs acc ∨
      ∃ next, windowTake r acc = some next ∧
        WindowPath yes need finalList finalDyadic finalRemaining rs next := by
  have valid := path.valid.2
  have nn := fun q (hq : q ∈ rs) => path.gain_nonneg q (List.mem_cons_of_mem _ hq)
  have cp := fun q (hq : q ∈ rs) => path.cost_pos q (List.mem_cons_of_mem _ hq)
  cases hit : yes r with
  | false =>
    left
    refine ⟨valid,nn,cp,path.cap_nonneg,?_,?_,?_,?_,?_⟩
    · simpa [windowPickedProd,hit] using path.price
    · simpa [windowPickedProd,hit] using path.abundance
    · simpa [windowPickedProd,hit] using path.remaining
    · simpa [windowPickedDyadic,hit] using path.dyadic
    · simpa [windowPickedValues,hit] using path.selected
  | true =>
    right
    let d := r.choice.oddPart
    let n := r.choice.value
    let tailD := windowPickedProd yes (fun q => q.choice.oddPart) rs
    let tailR := windowPickedProd yes (fun q => q.choice.value) rs
    let tailS := windowPickedProd yes (fun q => q.choice.value+1) rs
    have dp : 0 < d := path.cost_pos r List.mem_cons_self hit
    have rem : acc.remaining = d * (tailD * finalRemaining) := by
      simpa [d,tailD,windowPickedProd,hit,mul_assoc] using path.remaining
    have afford : acc.remaining % d = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨tailD * finalRemaining,rem⟩
    have final_abundance : (acc.abundanceDen * (n+1)) * tailS <
        (acc.abundanceNum * n) * tailR := by
      simpa [windowPickedProd,hit,n,tailR,tailS,mul_assoc] using path.abundance
    have denominator_bound : tailR ≤ tailS := windowPickedEuler yes rs
    have single : acc.abundanceDen * (n+1) < acc.abundanceNum * n :=
      Nat.lt_of_mul_lt_mul_right
        ((Nat.mul_le_mul_left _ denominator_bound).trans_lt final_abundance)
    let next : WindowAcc := ⟨acc.remaining/d,n::acc.selected,
      acc.dyadic+r.choice.dyadicExponent,acc.abundanceNum*n,acc.abundanceDen*(n+1),acc.cap*r.gain⟩
    have stepping : windowTake r acc = some next := by
      change (if acc.remaining % d = 0 ∧ acc.abundanceDen*(n+1) < acc.abundanceNum*n
        then some next else none) = some next
      rw [if_pos ⟨afford,single⟩]
    refine ⟨next,stepping,valid,nn,cp,mul_nonneg path.cap_nonneg
      (path.gain_nonneg r List.mem_cons_self),?_,final_abundance,?_,?_,?_⟩
    · simpa [next,windowPickedProd,hit,mul_assoc] using path.price
    · change acc.remaining / d = tailD * finalRemaining
      rw [rem,Nat.mul_div_cancel_left _ dp]
    · simpa [next,windowPickedDyadic,hit,add_assoc] using path.dyadic
    · simpa [next,windowPickedValues,hit,List.append_assoc,n] using path.selected

theorem windowSweep_follows {β : Type*} (yes : WindowRow → Bool) (need : ℚ)
    (finalList : List ℕ) (finalDyadic finalRemaining : ℕ)
    (finish : WindowAcc → Option (List β)) (goal : β → Prop)
    (emit : ∀ acc bs, acc.selected = finalList → acc.dyadic = finalDyadic →
      acc.remaining = finalRemaining → finish acc = some bs → ∃ b ∈ bs, goal b)
    (rs : List WindowRow) (acc : WindowAcc) (bs : List β)
    (initial : WindowPath yes need finalList finalDyadic finalRemaining rs acc)
    (accepted : windowSweep (windowPrune need) windowTake finish rs acc = some bs) :
    ∃ b ∈ bs, goal b := by
  apply windowSweep_complete (windowPrune need) windowTake finish
    (WindowPath yes need finalList finalDyadic finalRemaining) goal
    (fun _ _ h => h.keep) (fun _ _ _ h => h.next) _ rs acc bs initial accepted
  intro a outputs path done
  apply emit a outputs
  · simpa [windowPickedValues] using path.selected
  · simpa [windowPickedDyadic] using path.dyadic
  · simpa [windowPickedProd] using path.remaining
  · exact done

end FleetCertificate
