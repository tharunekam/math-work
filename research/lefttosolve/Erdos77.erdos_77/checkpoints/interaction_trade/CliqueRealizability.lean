import Init

namespace Erdos77CliqueRealizability

inductive Vertex (E W S : Type) where
  | old : E → Vertex E W S
  | new : W → Vertex E W S
  | retained : S → Vertex E W S

structure Rectangle (E W : Type) where
  color : Bool
  rows : E → Prop
  columns : W → Prop

/-- Every fixed edge between distinct vertices of a candidate has its target color.
The old--new pairs can have `none` as their fixed edge. -/
def coherent {V : Type} (fixed : V → V → Option Bool) (c : Bool) (A : V → Prop) : Prop :=
  ∀ a b, A a → A b → a ≠ b → ∀ d, fixed a b = some d → d = c

/-- Projection of a coherent candidate. Its size and retained side add restrictions
in an actual Ramsey interface and are unnecessary for this necessary condition. -/
def projected {E W S : Type} (fixed : Vertex E W S → Vertex E W S → Option Bool)
    (r : Rectangle E W) : Prop :=
  ∃ A, coherent fixed r.color A ∧
    (∀ e, r.rows e ↔ A (.old e)) ∧ (∀ w, r.columns w ↔ A (.new w))

/-- Two distinct column endpoints that appear in one rectangle of color c. -/
def coColumns {E W : Type} (F : Rectangle E W → Prop) (c : Bool) (x y : W) : Prop :=
  x ≠ y ∧ ∃ r, F r ∧ r.color = c ∧ r.columns x ∧ r.columns y

theorem coColumns_mono {E W : Type} {F G : Rectangle E W → Prop}
    (sub : ∀ r, F r → G r) {c : Bool} {x y : W} (h : coColumns F c x y) :
    coColumns G c x y := by
  obtain ⟨hne, r, hr, hc, hx, hy⟩ := h
  exact ⟨hne, r, sub r hr, hc, hx, hy⟩

theorem fixed_color_of_coColumns {E W S : Type}
    (fixed : Vertex E W S → Vertex E W S → Option Bool) (χ : W → W → Bool)
    (inside : ∀ x y, x ≠ y → fixed (.new x) (.new y) = some (χ x y))
    {F : Rectangle E W → Prop} (realized : ∀ r, F r → projected fixed r)
    {c : Bool} {x y : W} (h : coColumns F c x y) : χ x y = c := by
  obtain ⟨hne, r, hr, hc, hx, hy⟩ := h
  obtain ⟨A, good, _, cols⟩ := realized r hr
  have distinct : (Vertex.new x : Vertex E W S) ≠ .new y := fun heq =>
    hne (Vertex.new.inj heq)
  exact (good _ _ ((cols x).mp hx) ((cols y).mp hy) distinct (χ x y) (inside x y hne)).trans hc

/-- The fixed side contains no injection of a monochromatic k-clique. -/
def avoids {W : Type} (χ : W → W → Bool) (c : Bool) (k : Nat) : Prop :=
  ¬ ∃ f : Fin k → W, (∀ i j, f i = f j → i = j) ∧
    ∀ i j, i ≠ j → χ (f i) (f j) = c

theorem card_lt_of_mono_injection {W : Type} {n k : Nat} {χ : W → W → Bool}
    {c : Bool} (avoidsK : avoids χ c k) (f : Fin n → W)
    (inj : ∀ i j, f i = f j → i = j)
    (edges : ∀ i j, i ≠ j → χ (f i) (f j) = c) : n < k := by
  apply Nat.lt_of_not_ge
  intro hkn
  apply avoidsK
  let incl (i : Fin k) : Fin n := i.castLE hkn
  have inclInj : ∀ i j, incl i = incl j → i = j := by
    intro i j h
    exact Fin.ext (congrArg (fun z : Fin n => z.val) h)
  refine ⟨fun i => f (incl i), ?_, ?_⟩
  · intro i j h
    exact inclInj i j (inj _ _ h)
  · intro i j h
    exact edges _ _ (fun heq => h (inclInj _ _ heq))

/-- Complete same-color column co-occurrence in any retained subfamily forces n<k.
The guarded row clauses supply `pairs` using the rectangle through (i,i),(i,j). -/
theorem card_lt_of_retained_coColumns {E W S : Type} {n k : Nat}
    (fixed : Vertex E W S → Vertex E W S → Option Bool) (χ : W → W → Bool)
    (inside : ∀ x y, x ≠ y → fixed (.new x) (.new y) = some (χ x y))
    {F G : Rectangle E W → Prop} (sub : ∀ r, F r → G r)
    (realized : ∀ r, G r → projected fixed r) {c : Bool} (avoidsK : avoids χ c k)
    (f : Fin n → W) (pairs : ∀ i j, i ≠ j → coColumns F c (f i) (f j)) : n < k := by
  apply card_lt_of_mono_injection avoidsK f
  · intro i j h
    by_cases hij : i = j
    · exact hij
    · exact False.elim ((pairs i j hij).1 h)
  · intro i j hij
    exact fixed_color_of_coColumns fixed χ inside realized (coColumns_mono sub (pairs i j hij))

end Erdos77CliqueRealizability

#print axioms Erdos77CliqueRealizability.coColumns_mono
#print axioms Erdos77CliqueRealizability.fixed_color_of_coColumns
#print axioms Erdos77CliqueRealizability.card_lt_of_mono_injection
#print axioms Erdos77CliqueRealizability.card_lt_of_retained_coColumns
