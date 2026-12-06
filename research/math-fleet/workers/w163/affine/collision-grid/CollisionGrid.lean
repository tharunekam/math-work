import Lean

namespace W163.CollisionGrid

set_option maxHeartbeats 4000000 in
theorem forceContrast (p q r a b g : Bool)
    (h₁ : g = ((p ^^ r) ^^ a))
    (h₂ : g = ((r ^^ q) ^^ b)) :
    (p ^^ q) = (a ^^ b) := by
  cases p <;> cases q <;> cases r <;> cases a <;> cases b <;> cases g <;> simp_all

set_option maxHeartbeats 4000000 in
theorem triangleContrast (a b c d e f : Bool)
    (h : ((a ^^ b) ^^ c) = ((d ^^ e) ^^ f)) :
    ((a ^^ d) ^^ (b ^^ e)) = (c ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all

set_option maxHeartbeats 4000000 in
theorem parallelContrast (a b c d e : Bool)
    (h : ((a ^^ c) ^^ e) = ((b ^^ d) ^^ e)) :
    (a ^^ b) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

-- A representative in each sum fiber constructs all the forced contrasts.
def fiberOffset {A B S : Type} (sum : A → B → S)
    (alpha : A → A → Bool) (beta : B → B → Bool)
    (ra : S → A) (rb : S → B) (a : A) (b : B) : Bool :=
  alpha a (ra (sum a b)) ^^ beta b (rb (sum a b))

theorem fiberOffsetSpec {A B S : Type} (sum : A → B → S)
    (alpha : A → A → Bool) (beta : B → B → Bool)
    (ra : S → A) (rb : S → B) (a c : A) (b d : B)
    (hs : sum a b = sum c d)
    (ht : ((alpha a (ra (sum a b)) ^^ alpha c (ra (sum a b))) ^^ alpha a c) =
          ((beta b (rb (sum a b)) ^^ beta d (rb (sum a b))) ^^ beta b d)) :
    (fiberOffset sum alpha beta ra rb a b ^^ fiberOffset sum alpha beta ra rb c d) =
      (alpha a c ^^ beta b d) := by
  unfold fiberOffset
  rw [← hs]
  exact triangleContrast _ _ _ _ _ _ ht

set_option maxHeartbeats 4000000 in
theorem descendedEdges (p₀ p₁ q₀ q₁ a b d₀ d₁ : Bool)
    (h₀ : (p₀ ^^ q₀) = d₀) (h₁ : (p₁ ^^ q₁) = d₁)
    (h : (a ^^ b) = (d₀ ^^ d₁)) :
    ((p₀ ^^ p₁) ^^ a) = ((q₀ ^^ q₁) ^^ b) := by
  rw [← h₀, ← h₁] at h
  cases p₀ <;> cases p₁ <;> cases q₀ <;> cases q₁ <;> cases a <;> cases b <;> simp_all

-- Abstract occurrence descent, covering both orientations.
theorem labelDescends {P S E : Type} (sigma : P → S)
    (src tgt : E → P) (label : E → Bool) (p : P → Bool)
    (D : P → P → Bool)
    (contrast : ∀ x y, sigma x = sigma y → (p x ^^ p y) = D x y)
    (coherence : ∀ e f, sigma (src e) = sigma (src f) →
      sigma (tgt e) = sigma (tgt f) →
      (label e ^^ label f) = (D (src e) (src f) ^^ D (tgt e) (tgt f)))
    (e f : E) (hs : sigma (src e) = sigma (src f))
    (ht : sigma (tgt e) = sigma (tgt f)) :
    ((p (src e) ^^ p (tgt e)) ^^ label e) =
    ((p (src f) ^^ p (tgt f)) ^^ label f) := by
  exact descendedEdges _ _ _ _ _ _ _ _
    (contrast _ _ hs) (contrast _ _ ht) (coherence e f hs ht)

set_option maxHeartbeats 4000000 in
theorem sameContrast (a b c d : Bool)
    (h : (a ^^ b) = (c ^^ d)) : (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

-- Difference between two solutions descends to the image vertex set.
theorem solutionDifferenceDescends {P S : Type} (sigma : P → S)
    (p q : P → Bool)
    (h : ∀ x y, sigma x = sigma y → (p x ^^ p y) = (q x ^^ q y))
    (x y : P) (hs : sigma x = sigma y) :
    (p x ^^ q x) = (p y ^^ q y) := by
  exact sameContrast _ _ _ _ (h x y hs)

set_option maxHeartbeats 4000000 in
theorem switchIdentity (p q a b g : Bool)
    (h : g = (p ^^ q)) :
    ((g ^^ a) ^^ b) = ((p ^^ a) ^^ (q ^^ b)) := by
  cases p <;> cases q <;> cases a <;> cases b <;> cases g <;> simp_all

theorem switchingPreserves {P S E : Type} (sigma : P → S)
    (src tgt : E → P) (label : E → Bool)
    (p : P → Bool) (g : S → S → Bool) (f : S → Bool)
    (h : ∀ e, (g (sigma (src e)) (sigma (tgt e)) ^^ label e) =
      (p (src e) ^^ p (tgt e))) (e : E) :
    ((((g (sigma (src e)) (sigma (tgt e)) ^^ f (sigma (src e))) ^^
        f (sigma (tgt e))) ^^ label e)) =
      ((p (src e) ^^ f (sigma (src e))) ^^ (p (tgt e) ^^ f (sigma (tgt e)))) := by
  have h₁ := switchIdentity (p (src e)) (p (tgt e))
    (f (sigma (src e))) (f (sigma (tgt e)))
    (g (sigma (src e)) (sigma (tgt e)) ^^ label e) (h e)
  generalize g (sigma (src e)) (sigma (tgt e)) = v at *
  generalize label e = l at *
  generalize f (sigma (src e)) = a at *
  generalize f (sigma (tgt e)) = b at *
  cases v <;> cases l <;> cases a <;> cases b <;> simpa using h₁

#print axioms forceContrast
#print axioms triangleContrast
#print axioms parallelContrast
#print axioms fiberOffsetSpec
#print axioms labelDescends
#print axioms solutionDifferenceDescends
#print axioms switchingPreserves

end W163.CollisionGrid
