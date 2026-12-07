import Init

namespace NativeCarrierCover

universe u v

/-- Every realized marked sign occurs in a viable physical row whose complete
signed entries are realized. This is the finite-catalogue hypothesis. -/
def Complete {Sign : Type u} {Row : Type v}
    (holds marked : Sign → Prop) (live : Row → Prop) (entry : Row → Sign → Prop) : Prop :=
  ∀ a, marked a → holds a → ∃ r, live r ∧ entry r a ∧ ∀ x, entry r x → holds x

/-- An unmarked sign can imply itself. Uniform entailment by its carriers
requires the explicit markedness premise. -/
def Forces {Sign : Type u} {Row : Type v}
    (marked : Sign → Prop) (live : Row → Prop) (entry : Row → Sign → Prop)
    (a x : Sign) : Prop :=
  a = x ∨ (marked a ∧ ∀ r, live r → entry r a → entry r x)

theorem forced_signed_entry {Sign : Type u} {Row : Type v}
    {holds marked : Sign → Prop} {live : Row → Prop} {entry : Row → Sign → Prop}
    (complete : Complete holds marked live entry) {a x : Sign}
    (h : Forces marked live entry a x) (ha : holds a) : holds x := by
  rcases h with hax | ⟨hma, uniform⟩
  · exact hax ▸ ha
  · obtain ⟨r, hr, hra, sound⟩ := complete a hma ha
    exact sound x (uniform r hr hra)

theorem empty_carrier_excludes_signed_entry {Sign : Type u} {Row : Type v}
    {holds marked : Sign → Prop} {live : Row → Prop} {entry : Row → Sign → Prop}
    (complete : Complete holds marked live entry) {a : Sign} (hm : marked a)
    (empty : ∀ r, live r → ¬ entry r a) : ¬ holds a := by
  intro ha
  obtain ⟨r, hr, hra, _⟩ := complete a hm ha
  exact empty r hr hra

/-- Arbitrary positive Horn consequences of the hypotheses may follow a
uniform-carrier step. This relation also admits multiple successive steps. -/
inductive Derives {Sign : Type u} {Row : Type v}
    (marked : Sign → Prop) (live : Row → Prop) (entry : Row → Sign → Prop)
    (horn : Sign → Sign → Prop) (assumed : Sign → Prop) : Sign → Prop where
  | given {a} : assumed a → Derives marked live entry horn assumed a
  | carrier {a x} : Derives marked live entry horn assumed a →
      Forces marked live entry a x → Derives marked live entry horn assumed x
  | rule {a x} : Derives marked live entry horn assumed a →
      horn a x → Derives marked live entry horn assumed x

theorem derived_signed_entry {Sign : Type u} {Row : Type v}
    {holds marked assumed : Sign → Prop} {live : Row → Prop}
    {entry : Row → Sign → Prop} {horn : Sign → Sign → Prop}
    (complete : Complete holds marked live entry)
    (ruleSound : ∀ a x, horn a x → holds a → holds x)
    (assumedSound : ∀ a, assumed a → holds a) {x : Sign}
    (hx : Derives marked live entry horn assumed x) : holds x := by
  induction hx with
  | given h => exact assumedSound _ h
  | carrier _ h ih => exact forced_signed_entry complete h ih
  | rule _ h ih => exact ruleSound _ _ h ih

theorem forbidden_of_covered_signed_clause {Sign : Type u} {Row : Type v}
    {holds marked assumed clause : Sign → Prop} {live : Row → Prop}
    {entry : Row → Sign → Prop} {horn : Sign → Sign → Prop}
    (complete : Complete holds marked live entry)
    (ruleSound : ∀ a x, horn a x → holds a → holds x)
    (forbidden : ¬ (∀ x, clause x → holds x))
    (covers : ∀ x, clause x → Derives marked live entry horn assumed x) :
    ¬ (∀ a, assumed a → holds a) := by
  intro h
  apply forbidden
  intro x hx
  exact derived_signed_entry complete ruleSound h (covers x hx)

theorem forbidden_pair_of_carrier_cover {Sign : Type u} {Row : Type v}
    {holds marked clause : Sign → Prop} {live : Row → Prop}
    {entry : Row → Sign → Prop} (complete : Complete holds marked live entry)
    {a b : Sign} (forbidden : ¬ (∀ x, clause x → holds x))
    (covers : ∀ x, clause x →
      Forces marked live entry a x ∨ Forces marked live entry b x) :
    ¬ (holds a ∧ holds b) := by
  intro hab
  apply forbidden
  intro x hx
  rcases covers x hx with ha | hb
  · exact forced_signed_entry complete ha hab.1
  · exact forced_signed_entry complete hb hab.2

end NativeCarrierCover
