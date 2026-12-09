import E19SurvivorSafety
import E19PrunedH3Assembly

namespace E19PrunedTail
open E19AutomaticExtension E19LayerWitness E19CensusAdvance E19CensusInduction
open E19CensusInvariants E19Unordered E19IndexedCensus E19SurvivorRouter
open E19SurvivorSafety E19PaletteTransport E19PrunedH3Assembly

/-- The original extension machinery transports a physical line to a candidate of
the current representative. Its child may be used directly as the next
representative, without computing a row-canonical normal form. -/
theorem visit {old p : List Nat} {m : Nat} (iso : Equivalent 12 old p)
    (nd : old.Nodup) (legal : Legal (m :: old)) (regularity : regular p = true) :
    ∃ x ∈ candidates p, Equivalent 12 (m :: old) (x :: p) := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    bne_iff_ne] at regularity
  obtain ⟨⟨⟨modelND,widthLimit⟩,small⟩,packed⟩ := regularity
  cases legal with
  | extend previous bound linear lower upper budget =>
    obtain ⟨sameMin,sameLoss⟩ := numerical_budgets (size_multiset iso nd modelND previous.bounds)
    exact E19TransportExtension.step (width := width p) (minimum := minimum p) (cost := loss p)
      iso bound small packed widthLimit linear (sameMin ▸ lower) upper (sameLoss ▸ budget)

def ClosedTail (p : List Nat) : Prop :=
  regular p = true ∧ ∀ x ∈ candidates p, Classified (x :: p) ∧ regular (x :: p) = true ∧
    ∀ y ∈ candidates (x :: p), Classified (y :: x :: p)

def Tails (active : Bank) : Prop := ∀ p ∈ active.rows, ClosedTail p

theorem route_only {source active : Bank} (split : Routed source active)
    {old : List Nat} (known : Alternative source old) (legal : Legal old) (nd : old.Nodup) :
    Alternative active old := by
  rcases known with safe | ⟨p,hp,iso⟩
  · exact Or.inl safe
  · rcases split p hp with ⟨k,code,cert⟩ | member
    · exact Or.inl (cut_is_safe legal nd iso cert)
    · exact Or.inr ⟨p,member,iso⟩

theorem classify_one {active : Bank} (checked : Tails active) {old : List Nat} {m : Nat}
    (known : Alternative active old) (legal : Legal (m :: old)) (nd : (m :: old).Nodup) :
    Classified (m :: old) := by
  rcases known with safe | ⟨p,hp,iso⟩
  · exact Or.inr (Or.inl (safe [m] legal))
  · have rows := checked p hp
    obtain ⟨x,hx,first⟩ := visit iso (List.nodup_cons.mp nd).2 legal rows.1
    exact E19PrunedH3Assembly.transport first (rows.2 x hx).1

theorem classify_two {active : Bank} (checked : Tails active) {old : List Nat} {m n : Nat}
    (known : Alternative active old) (legal : Legal (n :: m :: old)) (nd : (n :: m :: old).Nodup) :
    Classified (n :: m :: old) := by
  rcases known with safe | ⟨p,hp,iso⟩
  · exact Or.inr (Or.inl (safe [n,m] legal))
  · have rows := checked p hp
    have prev : Legal (m :: old) := by cases legal with | extend h _ _ _ _ _ => exact h
    have firstND := (List.nodup_cons.mp nd).2
    obtain ⟨x,hx,first⟩ := visit iso (List.nodup_cons.mp firstND).2 prev rows.1
    have child := rows.2 x hx
    obtain ⟨y,hy,second⟩ := visit first firstND legal child.2.1
    exact E19PrunedH3Assembly.transport second (child.2.2 y hy)

def AtNine (bank : Bank) : Prop :=
  ∀ rows : List Nat, Legal rows → rows.Nodup → rows.length = 9 → Alternative bank rows

theorem exact_ten {bank : Bank} (known : AtNine bank) (checked : Tails bank) : ExactAt 10 := by
  intro rows legal nd size
  cases rows with
  | nil => simp at size
  | cons m tail =>
    have prev : Legal tail := by cases legal with | extend h _ _ _ _ _ => exact h
    have nine : tail.length = 9 := by simp only [List.length_cons] at size; omega
    exact classify_one checked (known tail prev (List.nodup_cons.mp nd).2 nine) legal nd

theorem exact_eleven {bank : Bank} (known : AtNine bank) (checked : Tails bank) : ExactAt 11 := by
  intro rows legal nd size
  cases rows with
  | nil => simp at size
  | cons n tail =>
    cases tail with
    | nil => simp at size
    | cons m old =>
      have prev : Legal (m :: old) := by cases legal with | extend h _ _ _ _ _ => exact h
      have before : Legal old := by cases prev with | extend h _ _ _ _ _ => exact h
      have nine : old.length = 9 := by simp only [List.length_cons] at size; omega
      have firstND := (List.nodup_cons.mp nd).2
      exact classify_two checked (known old before (List.nodup_cons.mp firstND).2 nine) legal nd

end E19PrunedTail
#print axioms E19PrunedTail.visit
#print axioms E19PrunedTail.route_only
#print axioms E19PrunedTail.classify_one
#print axioms E19PrunedTail.classify_two
#print axioms E19PrunedTail.exact_ten
#print axioms E19PrunedTail.exact_eleven
