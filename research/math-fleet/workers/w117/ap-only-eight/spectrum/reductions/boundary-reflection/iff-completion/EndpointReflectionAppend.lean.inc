namespace W117EndpointReflection

open Green17Bridge

/-- The left endpoint can be colored red exactly when each left endpoint pair
contains a blue cell on the extended board. -/
def LeftPairs (f : Nat → Bool) : Prop :=
  ∀ d, 0 < d → d ≤ 139 → extended f (2*d) = false ∨ f d = false

private theorem flipped_left_pair (f : Nat → Bool) (d : Nat) (fit : d ≤ 139) :
    (reversed f (278-2*d) = false ∨ reversed f (278-d) = false) ↔
    (extended f (2*d) = false ∨ f d = false) := by
  have h₂ : 278-(278-2*d) = 2*d := by omega
  have h₁ : 278-(278-d) = d := by omega
  have hd : d ≠ 278 := by omega
  simp only [reversed, h₂, h₁]
  simp only [extended, if_neg hd]

/-- Necessary and sufficient boundary condition on any counterexample model
for reversal around the virtual red endpoint to give a second model. -/
theorem reversed_model_iff (f : Nat → Bool) (model : counterexampleCNF.eval f = true) :
    counterexampleCNF.eval (reversed f) = true ↔
      f 1 = false ∧ f 2 = false ∧ LeftPairs f := by
  constructor
  · intro h
    have p := (packet_iff (reversed f)).mp h
    refine ⟨?_, ?_, ?_⟩
    · simpa [reversed, extended] using p.last
    · simpa [reversed, extended] using p.previous
    · intro d hd fit
      exact (flipped_left_pair f d fit).mp (p.endpoint d hd fit)
  · rintro ⟨b₁, b₂, left⟩
    have h := (packet_iff f).mp model
    have r : AP (reversed f) 279 2 false := reverse_ap (extend_red h)
    have b : AP (reversed f) 279 16 true := reverse_ap (extend_blue h)
    apply (packet_iff _).mpr
    refine ⟨restrict_ap r, restrict_ap b, ?_, ?_, ?_⟩
    · intro d hd fit
      exact (flipped_left_pair f d fit).mpr (left d hd fit)
    · simpa [reversed, extended] using b₁
    · simpa [reversed, extended] using b₂

/-- Three endpoint pairs follow immediately from the two new boundary cells
and the old penultimate cell. -/
def EssentialLeftPairs (f : Nat → Bool) : Prop :=
  ∀ d, 3 ≤ d → d ≤ 139 → d ≠ 138 → extended f (2*d) = false ∨ f d = false

theorem left_pairs_iff_essential {f : Nat → Bool} (h : Packet f)
    (b₁ : f 1 = false) (b₂ : f 2 = false) :
    LeftPairs f ↔ EssentialLeftPairs f := by
  constructor
  · intro pairs d low high _
    exact pairs d (by omega) high
  · intro essential d low high
    by_cases e₁ : d = 1
    · subst d; exact Or.inr b₁
    by_cases e₂ : d = 2
    · subst d; exact Or.inr b₂
    by_cases e₃ : d = 138
    · subst d
      exact Or.inl (by simpa [extended] using h.previous)
    exact essential d (by omega) high e₃

theorem reversed_model_iff_essential (f : Nat → Bool) (h : counterexampleCNF.eval f = true) :
    counterexampleCNF.eval (reversed f) = true ↔
      f 1 = false ∧ f 2 = false ∧ EssentialLeftPairs f := by
  rw [reversed_model_iff f h]
  constructor
  · rintro ⟨b₁, b₂, left⟩
    exact ⟨b₁, b₂, (left_pairs_iff_essential ((packet_iff f).mp h) b₁ b₂).mp left⟩
  · rintro ⟨b₁, b₂, core⟩
    exact ⟨b₁, b₂, (left_pairs_iff_essential ((packet_iff f).mp h) b₁ b₂).mpr core⟩

/-- Reflecting twice keeps every ordinary cell except the old first cell,
which becomes the virtual endpoint color. -/
theorem double_reversed (f : Nat → Bool) (i : Nat) (fit : i < 278) :
    reversed (reversed f) i = (if i = 0 then true else f i) := by
  by_cases z : i = 0
  · subst i
    simp [reversed, extended]
  · have h : 278-i ≠ 278 := by omega
    have same : 278-(278-i) = i := by omega
    simp [reversed, extended, z, h, same, show i ≠ 278 by omega]

/-- The two endpoint-normalized orientations are both original models, even
if the old first cell had to be recolored. -/
theorem normalized_partners (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (b₁ : f 1 = false) (b₂ : f 2 = false) (core : EssentialLeftPairs f) :
    counterexampleCNF.eval (reversed f) = true ∧
    counterexampleCNF.eval (reversed (reversed f)) = true ∧
    ∀ i, i < 278 → reversed (reversed f) i = (if i = 0 then true else f i) := by
  have h' := (reversed_model_iff_essential f h).mpr ⟨b₁, b₂, core⟩
  obtain ⟨r, g₁, g₂⟩ := boundary_of_model f h
  exact ⟨h', preserves (reversed f) h' r g₁ g₂, fun i hi => double_reversed f i hi⟩

/-- A blue boundary which cannot be reversed has a red doubled pair at one
of the 136 nontrivial distances. -/
theorem doubled_pair_of_failed_reversal (f : Nat → Bool) (h : counterexampleCNF.eval f = true)
    (b₁ : f 1 = false) (b₂ : f 2 = false)
    (fails : ¬ counterexampleCNF.eval (reversed f) = true) :
    ∃ d, 3 ≤ d ∧ d ≤ 139 ∧ d ≠ 138 ∧ extended f (2*d) = true ∧ f d = true := by
  classical
  by_contra noWitness
  apply fails
  apply (reversed_model_iff_essential f h).mpr
  refine ⟨b₁, b₂, ?_⟩
  intro d low high neq
  by_cases c : extended f (2*d) = false
  · exact Or.inl c
  by_cases b : f d = false
  · exact Or.inr b
  have red₂ : extended f (2*d) = true := by cases q : extended f (2*d) <;> simp_all
  have red₁ : f d = true := by cases q : f d <;> simp_all
  exact False.elim (noWitness ⟨d, low, high, neq, red₂, red₁⟩)

def SignedGuard (f : Nat → Bool) (guard : Clause) : Prop :=
  ∀ cell ∈ guard, f cell.1 = cell.2

theorem normalized_guard {f : Nat → Bool} {guard : Clause}
    (interior : ∀ p ∈ guard, 0 < p.1 ∧ p.1 < 278) :
    SignedGuard f guard ↔ SignedGuard (reversed (reversed f)) guard := by
  constructor <;> intro hv p hp
  · have fit := interior p hp
    rw [double_reversed f p.1 fit.2, if_neg (by omega)]
    exact hv p hp
  · have fit := interior p hp
    have val := hv p hp
    rw [double_reversed f p.1 fit.2, if_neg (by omega)] at val
    exact val

/-- For any guard avoiding physical index zero, endpoint canonicalization
preserves the existence of a model of that guard under the exact left-pair
boundary condition. -/
theorem red_first_exists_iff (guard : Clause)
    (interior : ∀ p ∈ guard, 0 < p.1 ∧ p.1 < 278) :
    (∃ f, counterexampleCNF.eval f = true ∧ SignedGuard f guard ∧
      f 0 = true ∧ f 1 = false ∧ f 2 = false) ↔
    (∃ f, counterexampleCNF.eval f = true ∧ SignedGuard f guard ∧
      f 1 = false ∧ f 2 = false ∧ EssentialLeftPairs f) := by
  constructor
  · rintro ⟨f, h, g, r, b₁, b₂⟩
    have rev := preserves f h r b₁ b₂
    exact ⟨f, h, g, (reversed_model_iff_essential f h).mp rev⟩
  · rintro ⟨f, h, g, b₁, b₂, left⟩
    obtain ⟨rev, both, _⟩ := normalized_partners f h b₁ b₂ left
    have cols := boundary_of_model (reversed f) rev
    exact ⟨reversed (reversed f), both, (normalized_guard interior).mp g, cols⟩

end W117EndpointReflection
#print axioms W117EndpointReflection.reversed_model_iff
#print axioms W117EndpointReflection.double_reversed

#print axioms W117EndpointReflection.reversed_model_iff_essential

#print axioms W117EndpointReflection.normalized_partners

#print axioms W117EndpointReflection.doubled_pair_of_failed_reversal

#print axioms W117EndpointReflection.red_first_exists_iff
