/- Append after PureBadLink and IntegerScale. All labels use original units. -/
namespace OMA.CoinCube489584

open OMA.S_mo_489584

def linkBudget (l H Y : ℕ) : ℕ := l + (l.factorial*((l+1)*(l.factorial*H^l)))*Y

def rankSuccessors (A : Finset ℕ) (R : ℕ → Multiset ℕ) (p H y : ℕ) : Finset ℕ :=
  if p ∣ y ∧ (R y).card < H then A.filter (fun s => (R (y+s)).card ≤ (R y).card) else ∅

def exactNegativePartners (A : Finset ℕ) (R : ℕ → Multiset ℕ) (q b : ℕ) : Finset ℕ :=
  A.filter fun s => b < s ∧ (R (s-b)).card = q

private theorem budget_of_link_power (m q H l X Y : ℕ) (hq : q < H) (hl : 0 < l)
    (hY : 0 < Y) (hX : X ≤ Y^l)
    (h : (m+1-l)^l ≤ l.factorial*((l*X+1)*(l.factorial*(q+2-1)^l))) :
    m ≤ linkBudget l H Y := by
  have hm := card_le_of_fiber_power m (q+2) l X Y hl hY hX h
  have hr : (q+2-1)^l ≤ H^l := Nat.pow_le_pow_left (by omega) l
  have hc := Nat.mul_le_mul_left l.factorial (Nat.mul_le_mul_left (l+1)
    (Nat.mul_le_mul_left l.factorial hr))
  exact hm.trans (Nat.add_le_add_left (Nat.mul_le_mul_right Y hc) l)

/-- Uniform successor-degree bound simultaneously for every reachable original
amount and every true submaximal rank. Off the pure residue or at higher rank
the chosen successor set is empty. -/
theorem card_rankSuccessors_le {S : Set ℕ} (hu : UniqueSSR S) (hp : ∀ s ∈ S, 0 < s)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧ ∀ M, IsRep S n M → (R n).card ≤ M.card)
    (p H l X Y : ℕ) (hl : 0 < l) (hY : 0 < Y) (hX : X ≤ Y^l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (A : Finset ℕ) (hA : ∀ s ∈ A, s ∈ S ∧ p ∣ s ∧ s ≤ X) (y : ℕ) :
    (rankSuccessors A R p H y).card ≤ linkBudget l H Y := by
  by_cases hy : p ∣ y ∧ (R y).card < H
  · rw [rankSuccessors, if_pos hy]
    let E := A.filter fun s => (R (y+s)).card ≤ (R y).card
    have hm (s : ℕ) (hs : s ∈ E) := hA s (Finset.mem_filter.mp hs).1
    apply budget_of_link_power E.card (R y).card H l X Y hy.2 hl hY hX
    exact pure_positive_bad_link_power hu hp R hR p H (R y).card y l X hy.2 hy.1 (by rfl)
      hprof E (fun s hs => (hm s hs).1) (fun s hs => (hm s hs).2.1)
      (fun s hs => (hm s hs).2.2) (fun _ hs => (Finset.mem_filter.mp hs).2)
  · simp [rankSuccessors,hy]

/-- Uniform upper bound on the negative partners counted by the signed strip. -/
theorem card_exactNegativePartners_le {S : Set ℕ} (hu : UniqueSSR S) (hp : ∀ s ∈ S, 0 < s)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧ ∀ M, IsRep S n M → (R n).card ≤ M.card)
    (p H q b l X Y : ℕ) (hq : q < H) (hb : 0 < b) (hdiv : p ∣ b)
    (hl : 0 < l) (hY : 0 < Y) (hX : X ≤ Y^l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (A : Finset ℕ) (hA : ∀ s ∈ A, s ∈ S ∧ p ∣ s ∧ s ≤ X) :
    (exactNegativePartners A R q b).card ≤ linkBudget l H Y := by
  let E := exactNegativePartners A R q b
  have hm (s : ℕ) (hs : s ∈ E) := hA s (Finset.mem_filter.mp hs).1
  apply budget_of_link_power E.card q H l X Y hq hl hY hX
  apply pure_negative_bad_link_power hu hp R hR p H q b l X hq hb hdiv hprof E
    (fun s hs => (hm s hs).1) (fun s hs => (hm s hs).2.1) (fun s hs => (hm s hs).2.2)
  intro s hs
  have hps : b < s ∧ (R (s-b)).card = q := (Finset.mem_filter.mp hs).2
  exact ⟨hps.1.le,hps.2.le⟩

/-- A certified nonincreasing shift lies in the concrete successor alphabet. -/
theorem mem_rankSuccessors {A : Finset ℕ} {R : ℕ → Multiset ℕ} {p H y s : ℕ}
    (hdiv : p ∣ y) (hrank : (R y).card < H) (hs : s ∈ A)
    (hle : (R (y+s)).card ≤ (R y).card) : s ∈ rankSuccessors A R p H y := by
  simp [rankSuccessors,hdiv,hrank,hs,hle]

end OMA.CoinCube489584

#check OMA.CoinCube489584.card_rankSuccessors_le
#print axioms OMA.CoinCube489584.card_rankSuccessors_le
#check OMA.CoinCube489584.card_exactNegativePartners_le
#print axioms OMA.CoinCube489584.card_exactNegativePartners_le
#check OMA.CoinCube489584.mem_rankSuccessors
#print axioms OMA.CoinCube489584.mem_rankSuccessors
