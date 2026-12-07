module
prelude
public import ExceptionalNine
public import Init.Data.Array.Lemmas
public section

namespace Erdos132.ExceptionalNine

abbrev Slot := Fin 36
abbrev Parent := Fin 45

@[expose] def orderedPairs : Array (Site × Site) :=
  #[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]

@[expose] def endpoints (e : Slot) : Site × Site := orderedPairs[e.val]!

@[expose] def colourBit (word : Nat) (x y : Site) : Bool :=
  let small := min x.val y.val
  let large := max x.val y.val
  let index := small*(17-small)/2 + (large-small-1)
  x != y && word / 2^(35-index) % 2 == 1

@[expose] def tableGraph (word : Nat) : Graph := fun x y => colourBit word x y=true

@[expose] def relabel (w : Nat) (x : Site) : Site :=
  ⟨w / 9^x.val % 9, Nat.mod_lt _ (by decide)⟩

@[expose] def ok (old new u v : Nat) (e : Slot) (chart : Nat) : Prop :=
  new ≤ old+1 ∧
  (∀ x y : Site, relabel chart x=relabel chart y → x=y) ∧
  ∀ x y : Site, (colourBit u x y=true ∨
      ((endpoints e).1 ≠ (endpoints e).2 ∧
      (((endpoints e).1=x ∧ (endpoints e).2=y) ∨ ((endpoints e).1=y ∧ (endpoints e).2=x)))) ↔
    colourBit v (relabel chart x) (relabel chart y)=true

instance (old new u v : Nat) (e : Slot) (chart : Nat) : Decidable (ok old new u v e chart) := by
  unfold ok
  infer_instance

theorem checked_chart {old new u v : Nat} {e : Slot} {w : Nat} (h : ok old new u v e w) :
    new≤old+1 ∧ Chart (inserted (tableGraph u) (endpoints e).1 (endpoints e).2) (tableGraph v) :=
  ⟨h.1, relabel w, fun eq => h.2.1 _ _ eq, h.2.2⟩

theorem all_pairs : ∀ a b : Site, a≠b →
    ∃ e : Slot, ((endpoints e).1=a ∧ (endpoints e).2=b) ∨
      ((endpoints e).1=b ∧ (endpoints e).2=a) := by decide +kernel

theorem from_ordered (depth : Shape → Nat) (mask : Shape → Nat)
    (oneStep : ∀ i, depth i<6 → ∀ e : Slot, ∃ j, depth j ≤ depth i+1 ∧
      Chart (inserted (tableGraph (mask i)) (endpoints e).1 (endpoints e).2) (tableGraph (mask j))) :
    ∀ i, depth i<6 → ∀ a b, ∃ j, depth j≤depth i+1 ∧ Chart
    (inserted (tableGraph (mask i)) a b) (tableGraph (mask j)) := by
  intro i small a b
  by_cases eq : a=b
  · subst b
    exact ⟨i, by omega, id, fun e => e, fun x y => by simp [inserted, AdjacentPair]⟩
  · obtain ⟨e, either⟩ := all_pairs a b eq
    obtain ⟨j, hj, f, inj, agree⟩ := oneStep i small e
    refine ⟨j, hj, f, inj, ?_⟩
    intro x y
    rcases either with ⟨ea, eb⟩|⟨eb, ea⟩
    · simpa only [ea, eb] using agree x y
    · have hab : (inserted (tableGraph (mask i)) a b) x y ↔ (inserted (tableGraph (mask i)) b a) x y := by
        unfold inserted AdjacentPair
        constructor
        · rintro (h | ⟨_, (⟨hx,hy⟩ | ⟨hx,hy⟩)⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Ne.symm eq, Or.inr ⟨hy,hx⟩⟩
          · exact Or.inr ⟨Ne.symm eq, Or.inl ⟨hy,hx⟩⟩
        · rintro (h | ⟨_, (⟨hx,hy⟩ | ⟨hx,hy⟩)⟩)
          · exact Or.inl h
          · exact Or.inr ⟨eq, Or.inr ⟨hy,hx⟩⟩
          · exact Or.inr ⟨eq, Or.inl ⟨hy,hx⟩⟩
      apply hab.trans
      simpa only [ea, eb] using agree x y

end Erdos132.ExceptionalNine
#print axioms Erdos132.ExceptionalNine.checked_chart
#print axioms Erdos132.ExceptionalNine.all_pairs
#print axioms Erdos132.ExceptionalNine.from_ordered
