import OriginalBridge

/- Conditional reversal of the endpoint-extended 279-point board. -/

namespace W117EndpointReflection

open Green17Bridge

abbrev Clause := List (Nat × Bool)

def Rows : List Clause :=
  apClauses 2 false ++ (apClauses 16 true ++
  (pairClauses ++ [[(277, false)], [(276, false)], witnessClause]))

def Holds (f : Nat → Bool) (c : Clause) : Prop :=
  ∃ l ∈ c, f l.1 = l.2

private theorem rows_iff (f : Nat → Bool) :
    counterexampleCNF.eval f = true ↔ ∀ c ∈ Rows, Holds f c := by
  change Rows.toArray.all (fun c => c.any (fun l => f l.1 == l.2)) = true ↔ _
  simp [Holds, List.any_eq_true]

def AP (f : Nat → Bool) (n m : Nat) (pol : Bool) : Prop :=
  ∀ a d, 0 < d → a + m*d < n → ∃ t, t ≤ m ∧ f (a+t*d) = pol

private theorem holds_ap (f : Nat → Bool) (m : Nat) (p : Bool) (a d : Nat) :
    Holds f (apClause m p a d) ↔ ∃ t, t ≤ m ∧ f (a+t*d) = p := by
  constructor
  · rintro ⟨l, hl, val⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
    exact ⟨t, by have := List.mem_range.mp ht; omega, val⟩
  · rintro ⟨t, ht, val⟩
    exact ⟨(a+t*d,p), List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩, val⟩

private theorem family (f : Nat → Bool) {m : Nat} (hm : 0 < m) (p : Bool) :
    (∀ c ∈ apClauses m p, Holds f c) ↔ AP f 278 m p := by
  constructor
  · intro h a d hd fit
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    change a + m * (j + 1) < 278 at fit
    apply (holds_ap f m p a (j+1)).mp
    apply h
    apply List.mem_flatMap.mpr
    have hprod : (j+1)*m ≤ 277 := by simpa [Nat.mul_comm] using (show m*(j+1) ≤ 277 by omega)
    have hj : j+1 ≤ 277/m := (Nat.le_div_iff_mul_le hm).mpr hprod
    refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩
  · intro h c hc
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    have := List.mem_range.mp ha
    exact (holds_ap f m p a (j+1)).mpr (h a (j+1) (by omega) (by omega))

structure Packet (f : Nat → Bool) : Prop where
  red3 : AP f 278 2 false
  blue17 : AP f 278 16 true
  endpoint : ∀ d, 0 < d → d ≤ 139 → f (278-2*d) = false ∨ f (278-d) = false
  last : f 277 = false
  previous : f 276 = false

private theorem pairs (f : Nat → Bool) :
    (∀ c ∈ pairClauses, Holds f c) ↔
    ∀ d, 0 < d → d ≤ 139 → f (278-2*d) = false ∨ f (278-d) = false := by
  constructor
  · intro h d hd bound
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    have hc : pairClause (j+1) ∈ pairClauses :=
      List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
    simpa [Holds, pairClause] using h _ hc
  · intro h c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    have := List.mem_range.mp hj
    simpa [Holds, pairClause] using h (j+1) (by omega) (by omega)

private theorem last_witness {f : Nat → Bool} (h : Packet f) : Holds f witnessClause := by
  obtain ⟨t, ht, red⟩ := h.blue17 261 1 (by decide) (by decide)
  simp only [Nat.mul_one] at red
  have small : t < 15 := by
    by_contra! high
    have cases : t = 15 ∨ t = 16 := by omega
    rcases cases with rfl | rfl
    · simp [h.previous] at red
    · simp [h.last] at red
  exact ⟨(261+t,true), List.mem_map.mpr ⟨t, List.mem_range.mpr small, rfl⟩, red⟩

theorem packet_iff (f : Nat → Bool) : counterexampleCNF.eval f = true ↔ Packet f := by
  rw [rows_iff]
  constructor
  · intro h
    refine ⟨(family f (by decide : 0 < 2) false).mp ?_,
      (family f (by decide : 0 < 16) true).mp ?_,
      (pairs f).mp ?_, ?_, ?_⟩
    · intro c hc; exact h c (by simp [Rows, hc])
    · intro c hc; exact h c (by simp [Rows, hc])
    · intro c hc; exact h c (by simp [Rows, hc])
    · simpa [Holds] using h [(277,false)] (by simp [Rows])
    · simpa [Holds] using h [(276,false)] (by simp [Rows])
  · intro h c hc
    simp only [Rows, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | hc | hc | rfl | rfl | rfl
    · exact (family f (m := 2) (by decide) false).mpr h.red3 _ hc
    · exact (family f (m := 16) (by decide) true).mpr h.blue17 _ hc
    · exact (pairs f).mpr h.endpoint _ hc
    · simpa [Holds] using h.last
    · simpa [Holds] using h.previous
    · exact last_witness h

def extended (f : Nat → Bool) (x : Nat) : Bool := if x=278 then true else f x

def reversed (f : Nat → Bool) (x : Nat) : Bool := extended f (278-x)

private theorem extend_red {f : Nat → Bool} (h : Packet f) : AP (extended f) 279 2 false := by
  intro a d hd fit
  by_cases inside : a+2*d < 278
  · obtain ⟨t, ht, val⟩ := h.red3 a d hd inside
    have bound := Nat.mul_le_mul_right d ht
    exact ⟨t, ht, by simpa [extended, show a+t*d ≠ 278 by omega] using val⟩
  · have endp : a+2*d = 278 := by omega
    rcases h.endpoint d hd (by omega) with v | v
    · refine ⟨0, by decide, ?_⟩
      simpa [extended, show a ≠ 278 by omega, show 278-2*d = a by omega] using v
    · refine ⟨1, by decide, ?_⟩
      simpa [extended, show a+d ≠ 278 by omega, show 278-d = a+d by omega] using v

private theorem extend_blue {f : Nat → Bool} (h : Packet f) : AP (extended f) 279 16 true := by
  intro a d hd fit
  by_cases inside : a+16*d < 278
  · obtain ⟨t, ht, val⟩ := h.blue17 a d hd inside
    have bound := Nat.mul_le_mul_right d ht
    exact ⟨t, ht, by simpa [extended, show a+t*d ≠ 278 by omega] using val⟩
  · exact ⟨16, by decide, by simp [extended, show a+16*d = 278 by omega]⟩

private theorem reverse_ap {u : Nat → Bool} {m : Nat} {p : Bool} (h : AP u 279 m p) :
    AP (fun x => u (278-x)) 279 m p := by
  intro a d hd fit
  let b := 278-(a+m*d)
  have bd : b+m*d < 279 := by dsimp [b]; omega
  obtain ⟨i, hi, col⟩ := h b d hd bd
  have ile := Nat.mul_le_mul_right d hi
  refine ⟨m-i, by omega, ?_⟩
  change u (278-(a+(m-i)*d)) = p
  have index : 278-(a+(m-i)*d) = b+i*d := by
    rw [Nat.sub_mul]
    dsimp [b]
    omega
  simpa only [index] using col

private theorem restrict_ap {u : Nat → Bool} {m : Nat} {p : Bool} (h : AP u 279 m p) :
    AP u 278 m p := by
  intro a d hd fit
  exact h a d hd (by omega)

theorem preserves (f : Nat → Bool) (model : counterexampleCNF.eval f = true)
    (first : f 0 = true) (second : f 1 = false) (third : f 2 = false) :
    counterexampleCNF.eval (reversed f) = true := by
  have packet := (packet_iff f).mp model
  have r : AP (reversed f) 279 2 false := reverse_ap (extend_red packet)
  have b : AP (reversed f) 279 16 true := reverse_ap (extend_blue packet)
  apply (packet_iff _).mpr
  refine ⟨restrict_ap r, restrict_ap b, ?_, ?_, ?_⟩
  · intro d hd bound
    obtain ⟨t, ht, v⟩ := r (278-2*d) d hd (by omega)
    have cases : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact Or.inl (by simpa using v)
    · exact Or.inr (by simpa [show 278-2*d+d = 278-d by omega] using v)
    · have at_end : 278-2*d+2*d = 278 := by omega
      simp [at_end, reversed, extended, first] at v
  · simpa [reversed, extended] using second
  · simpa [reversed, extended] using third

theorem boundary_of_model (f : Nat → Bool) (model : counterexampleCNF.eval f = true) :
    reversed f 0 = true ∧ reversed f 1 = false ∧ reversed f 2 = false := by
  have h := (packet_iff f).mp model
  simp [reversed, extended, h.last, h.previous]

theorem involutive_on (f : Nat → Bool) (first : f 0 = true) (i : Nat) (bound : i < 278) :
    reversed (reversed f) i = f i := by
  by_cases zero : i = 0
  · subst i; simp [reversed, extended, first]
  · have hi : 278-i ≠ 278 := by omega
    have same : 278-(278-i) = i := by omega
    simp [reversed, extended, hi, same, show i ≠ 278 by omega]

end W117EndpointReflection
#print axioms W117EndpointReflection.packet_iff
#print axioms W117EndpointReflection.preserves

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
