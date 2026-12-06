import MixedLayers

namespace Erdos142Interval90.Boundary.MixedForest
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.Boundary.MixedTail

/-- Code zero gives a count bound. A positive code identifies one of the original
four-term progressions on the 45 sites. Earlier rows in a certificate discharge
the alternatives that delete an early position of this progression. -/
def valid (tail b : Nat) (prior : List Nat) (m code : Nat) : Bool :=
  if code = 0 then decide (count m.testBit 0 22 ≤ b) else
    let a := (code-1)%45
    let d := 1+(code-1)/45
    let child := next tail (fun i => prior.contains (m ^^^ 2^i))
    decide (0 < d ∧ a+3*d < 45) &&
      (child a && (child (a+d) && (child (a+2*d) && child (a+3*d))))

theorem valid_sound {tail b m code : Nat} {prior : List Nat}
    (ready : ∀ p ∈ prior, Bounded tail p b)
    (ok : valid tail b prior m code = true) : Bounded tail m b := by
  by_cases leaf : code = 0
  · apply cardinal
    apply of_decide_eq_true
    simpa only [valid,if_pos leaf] using ok
  · let a := (code-1)%45
    let d := 1+(code-1)/45
    let child := next tail (fun i => prior.contains (m ^^^ 2^i))
    have h : (decide (0 < d ∧ a+3*d < 45) &&
        (child a && (child (a+d) && (child (a+2*d) && child (a+3*d))))) = true := by
      simpa only [valid,if_neg leaf,a,d,child] using ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨positive,inside⟩,p,q,r,s⟩ := h
    have site (i : Nat) (v : child i = true) : Reason tail m b i := by
      by_cases early : i < 22
      · have hit : prior.contains (m ^^^ 2^i) = true := by simpa only [child,next,if_pos early] using v
        have proved := ready _ (List.contains_iff_mem.mp hit)
        simpa only [Reason,if_pos early] using proved
      · simpa only [Reason,child,next,if_neg early] using v
    exact progression positive inside (site _ p) (site _ q) (site _ r) (site _ s)

abbrev Row := Nat × Nat
abbrev Entry := Nat × List Row

def collect (tail b : Nat) : List Row → List Nat
  | [] => []
  | (m,code)::rows =>
    let prior := collect tail b rows
    if valid tail b prior m code then m::prior else prior

theorem collect_sound {tail b : Nat} (rows : List Row) :
    ∀ m ∈ collect tail b rows, Bounded tail m b := by
  induction rows with
  | nil => simp [collect]
  | cons row rest ih =>
    obtain ⟨n,code⟩ := row
    intro m member
    by_cases ok : valid tail b (collect tail b rest) n code = true
    · simp only [collect,if_pos ok,List.mem_cons] at member
      rcases member with rfl | prior
      · exact valid_sound ih ok
      · exact ih _ prior
    · simp only [collect,if_neg ok] at member
      exact ih _ member

def accepts (available b : Nat) (e : Entry) : Bool := (collect e.1 b e.2).contains available

def Certified (available b : Nat) (tails : List Nat) : Prop :=
  ∀ tail ∈ tails, Bounded tail available b

theorem block {available b : Nat} (rows : List Entry) (ok : rows.all (accepts available b) = true) :
    Certified available b (rows.map Prod.fst) := by
  intro tail member
  obtain ⟨e,listed,rfl⟩ := List.mem_map.mp member
  have haveEntry : (collect e.1 b e.2).contains available = true := List.all_eq_true.mp ok e listed
  exact collect_sound _ _ (List.contains_iff_mem.mp haveEntry)

theorem append {available b : Nat} {xs ys : List Nat}
    (left : Certified available b xs) (right : Certified available b ys) :
    Certified available b (xs++ys) := by
  intro t member
  rcases List.mem_append.mp member with l | r
  · exact left _ l
  · exact right _ r

theorem layer {n available b : Nat} {tails : List Nat}
    (cover : ∀ v : Nat → Bool, Free v 23 → count v 0 23 = n → mask v 0 23 ∈ tails)
    (cert : Certified available b tails) : Layer n available b := by
  intro v free size
  exact cert _ (cover v free size)

end Erdos142Interval90.Boundary.MixedForest
