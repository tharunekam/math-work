import Mathlib

set_option warningAsError true

/-!
The definitions and finite-sum lemmas through represents_finset_sum are excerpts
of the w05 prospective proof of MO 259173 (archive 2ba55674955b548022624f0a9acd43b1306b30af,
proof SHA-256 ec1f830384f54a6246d5c65a48b2d3e0b1081ce72e9293707f5c6812ffb9275a).
The two cancellation proofs generalize its full-cube argument to each finite face.
-/

namespace MO259173.Positive

open Finset
open scoped Classical BigOperators

def DependsOn {ι V : Type} (s : Finset ι) (f : Finset ι → V) : Prop :=
  ∀ x y, (∀ i ∈ s, i ∈ x ↔ i ∈ y) → f x = f y

structure Atom (ι : Type) where
  support : Finset ι
  fires : Finset ι → Prop
  localOn : DependsOn support fires

structure Family (ι : Type) where
  Index : Type
  [finiteIndex : Finite Index]
  atom : Index → Atom ι

instance {ι : Type} (P : Family ι) : Finite P.Index := P.finiteIndex

noncomputable def Family.weight {ι : Type} (P : Family ι) (x : Finset ι) : ℕ :=
  Nat.card {i : P.Index // (P.atom i).fires x}

def Family.Bounded {ι : Type} (P : Family ι) (d : ℕ) : Prop :=
  ∀ i, (P.atom i).support.card ≤ d

def Represents {ι : Type} (m d : ℕ) (f : Finset ι → ZMod m) : Prop :=
  ∃ P : Family ι, P.Bounded d ∧ ∀ x, (P.weight x : ZMod m) = f x

theorem Represents.mono {ι : Type} {m d e : ℕ} {f : Finset ι → ZMod m}
    (h : Represents m d f) (hle : d ≤ e) : Represents m e f := by
  obtain ⟨P, hP, hf⟩ := h
  exact ⟨P, fun i => (hP i).trans hle, hf⟩

def Family.append {ι : Type} (P Q : Family ι) : Family ι where
  Index := P.Index ⊕ Q.Index
  atom := Sum.elim P.atom Q.atom

theorem Family.weight_append {ι : Type} (P Q : Family ι) (x : Finset ι) :
    (P.append Q).weight x = P.weight x + Q.weight x := by
  let A := {i : P.Index // (P.atom i).fires x}
  let B := {j : Q.Index // (Q.atom j).fires x}
  let E : {i : P.Index ⊕ Q.Index // ((P.append Q).atom i).fires x} ≃ A ⊕ B :=
    { toFun := fun i => match i with
        | ⟨.inl a, ha⟩ => .inl ⟨a, ha⟩
        | ⟨.inr b, hb⟩ => .inr ⟨b, hb⟩
      invFun := fun z => match z with
        | .inl a => ⟨.inl a.val, a.property⟩
        | .inr b => ⟨.inr b.val, b.property⟩
      left_inv := by rintro ⟨a | b, h⟩ <;> rfl
      right_inv := by rintro (⟨a, ha⟩ | ⟨b, hb⟩) <;> rfl }
  exact (Nat.card_congr E).trans Nat.card_sum

theorem Represents.add {ι : Type} {m d e : ℕ} {f g : Finset ι → ZMod m}
    (hf : Represents m d f) (hg : Represents m e g) :
    Represents m (max d e) (f + g) := by
  obtain ⟨P, hp, hP⟩ := hf
  obtain ⟨Q, hq, hQ⟩ := hg
  refine ⟨P.append Q, ?_, ?_⟩
  · intro i
    cases i with
    | inl i => exact (hp i).trans (le_max_left ..)
    | inr j => exact (hq j).trans (le_max_right ..)
  · intro x
    rw [Family.weight_append, Nat.cast_add, hP, hQ]
    rfl

/-- Every locally supported function is a sum of threshold indicators on the same support. -/
theorem represents_of_dependsOn {ι : Type} {m : ℕ} [NeZero m]
    (f : Finset ι → ZMod m) (s : Finset ι) (hs : DependsOn s f) :
    Represents m s.card f := by
  let P : Family ι :=
    { Index := Fin m
      atom := fun j =>
        { support := s
          fires := fun x => j.val < (f x).val
          localOn := fun x y h => by dsimp only; rw [hs x y h] } }
  refine ⟨P, fun _ => le_rfl, ?_⟩
  intro x
  let E : {i : Fin m // (P.atom i).fires x} ≃ Fin (f x).val :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨⟨i.val,i.isLt.trans (f x).val_lt⟩,i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : P.weight x = (f x).val :=
    (Nat.card_congr E).trans (Nat.card_fin _)
  rw [hcard, ZMod.natCast_zmod_val]

theorem represents_const {ι : Type} {m : ℕ} [NeZero m] (c : ZMod m) :
    Represents m 0 (fun _ : Finset ι => c) :=
  represents_of_dependsOn (fun _ => c) ∅ (fun _ _ _ => rfl)


/-- A finite sum preserves a common upper bound on Boolean support degrees. -/
theorem represents_finset_sum {ι κ : Type} {m d : ℕ} [NeZero m]
    (s : Finset κ) (f : κ → Finset ι → ZMod m)
    (h : ∀ i ∈ s, Represents m d (f i)) : Represents m d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (represents_const (ι := ι) (0 : ZMod m)).mono (Nat.zero_le d)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa using (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem signed_sum_atom_on_face {ι R : Type} [CommRing R]
    (a : Atom ι) (S : Finset ι) (ha : a.support.card < S.card) :
    ∑ t ∈ S.powerset,
        (-1 : R) ^ t.card * (if a.fires t then 1 else 0) = 0 := by
  classical
  obtain ⟨j, hjS, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card ha
  let s := S.erase j
  have hjs : j ∉ s := Finset.notMem_erase _ _
  have hS : insert j s = S := Finset.insert_erase hjS
  let g := fun t : Finset ι => (-1 : R) ^ t.card * (if a.fires t then 1 else 0)
  change ∑ t ∈ S.powerset, g t = 0
  rw [← hS, Finset.sum_powerset_insert hjs]
  have hneg : ∑ t ∈ s.powerset, g (insert j t) = ∑ t ∈ s.powerset, -g t := by
    apply Finset.sum_congr rfl
    intro t ht
    have hjt : j ∉ t := fun h => hjs ((Finset.mem_powerset.mp ht) h)
    have hfire : a.fires (insert j t) = a.fires t :=
      a.localOn _ _ fun i hi => by
        have hij : i ≠ j := by rintro rfl; exact hj hi
        simp [hij]
    by_cases h : a.fires t <;> simp [g, hfire, h, Finset.card_insert_of_notMem hjt, pow_succ]
  rw [hneg, Finset.sum_neg_distrib, add_neg_cancel]

theorem signed_face_zero_of_represents {ι : Type} {m d : ℕ}
    {f : Finset ι → ZMod m} (hf : Represents m d f) (S : Finset ι) (hd : d < S.card) :
    ∑ t ∈ S.powerset, (-1 : ZMod m) ^ t.card * f t = 0 := by
  classical
  obtain ⟨P, hP, heval⟩ := hf
  let _ := Fintype.ofFinite P.Index
  have hval (t : Finset ι) :
      f t = ∑ i : P.Index, (if (P.atom i).fires t then (1 : ZMod m) else 0) := by
    rw [← heval, Family.weight, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.sum_boole]
  simp_rw [hval, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => signed_sum_atom_on_face (P.atom i) S ((hP i).trans_lt hd)

/-- A subset expansion with no coefficient above d gives the exact w05 predicate
representation: each nonzero monomial depends on at most d bits. -/
theorem represents_of_subset_expansion {ι : Type} [Fintype ι] {m d : ℕ} [NeZero m]
    (f : Finset ι → ZMod m) (c : Finset ι → ZMod m)
    (hc : ∀ s, d < s.card → c s = 0) (heval : ∀ t, f t = ∑ s ∈ t.powerset, c s) :
    Represents m d f := by
  classical
  let term (s t : Finset ι) : ZMod m := if s ⊆ t then c s else 0
  have hterm (s : Finset ι) : Represents m d (term s) := by
    by_cases hs : s.card ≤ d
    · apply (represents_of_dependsOn (term s) s ?_).mono hs
      intro x y hxy
      have hsub : s ⊆ x ↔ s ⊆ y :=
        ⟨fun hx ⦃i⦄ hi => (hxy i hi).mp (hx hi), fun hy ⦃i⦄ hi => (hxy i hi).mpr (hy hi)⟩
      simp only [term, hsub]
    · have hz : term s = fun _ => 0 := by
        funext t
        simp [term, hc s (by omega)]
      rw [hz]
      exact (represents_const (ι := ι) (0 : ZMod m)).mono (Nat.zero_le d)
  have hf : f = ∑ s : Finset ι, term s := by
    funext t
    rw [Finset.sum_apply, heval]
    calc
      ∑ s ∈ t.powerset, c s = ∑ s ∈ t.powerset, term s t := by
        apply Finset.sum_congr rfl
        intro s hs
        simp [term, Finset.mem_powerset.mp hs]
      _ = ∑ s : Finset ι, term s t := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro s _ hs
        have hns : ¬ s ⊆ t := fun h => hs (Finset.mem_powerset.mpr h)
        simp [term, hns]
  rw [hf]
  exact represents_finset_sum Finset.univ term (fun s _ => hterm s)

end MO259173.Positive


namespace MO259173.BooleanMobius

open scoped BigOperators

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- The alternating subset sum, with the sign indexed by the summation set. -/
def signed (g : Finset ι → R) (s : Finset ι) : R :=
  ∑ t ∈ s.powerset, (-1 : R) ^ t.card * g t

omit [DecidableEq ι] in
theorem signed_congr {g h : Finset ι → R} {s : Finset ι}
    (eq_on : ∀ t ⊆ s, g t = h t) : signed g s = signed h s := by
  unfold signed
  apply Finset.sum_congr rfl
  intro t ht
  rw [eq_on t (Finset.mem_powerset.mp ht)]

omit [DecidableEq ι] in
theorem signed_sub (g h : Finset ι → R) (s : Finset ι) :
    signed (fun t => g t - h t) s = signed g s - signed h s := by
  simp only [signed, mul_sub, Finset.sum_sub_distrib]

theorem signed_insert (g : Finset ι → R) (e : ι) (s : Finset ι) (he : e ∉ s) :
    signed g (insert e s) = signed g s - signed (fun t => g (insert e t)) s := by
  unfold signed
  rw [Finset.sum_powerset_insert he, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply congrArg (fun v : R => (∑ t ∈ s.powerset, (-1 : R) ^ t.card * g t) + v)
  apply Finset.sum_congr rfl
  intro t ht
  have het : e ∉ t := fun h => he ((Finset.mem_powerset.mp ht) h)
  rw [Finset.card_insert_of_notMem het, pow_succ]
  ring

/-- The alternating subset transform is its own inverse. -/
theorem signed_signed (g : Finset ι → R) (s : Finset ι) :
    signed (signed g) s = g s := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp [signed]
  | @insert e s he ih =>
    let h : Finset ι → R := fun t => g (insert e t)
    have step :
        signed (fun t => signed g (insert e t)) s =
          signed (fun t => signed g t - signed h t) s := by
      apply signed_congr
      intro t ht
      exact signed_insert g e t (fun het => he (ht het))
    calc
      signed (signed g) (insert e s) = signed (signed h) s := by
        rw [signed_insert (signed g) e s he, step, signed_sub]
        ring
      _ = g (insert e s) := ih h

/-- Reconstruct a cube function on any finite face using its signed coefficients. -/
theorem reconstruction (g : Finset ι → R) (s : Finset ι) :
    (∑ t ∈ s.powerset, (-1 : R) ^ t.card * signed g t) = g s :=
  signed_signed g s

end MO259173.BooleanMobius



/-!
The definitions of Point, Bits, blockWeight and expand follow the w05 proof
FullClassification.lean (MO 259173, archive commit 2ba55674955b548022624f0a9acd43b1306b30af).
The signed faces and the first-shell criterion below supplement that proof.
-/

namespace MO259173.MixedDifference

noncomputable section
open scoped BigOperators

abbrev Point (m n : ℕ) := Fin n → ZMod m
abbrev Bits (m n : ℕ) := Fin n × Fin (m - 1)

def blockWeight {m n : ℕ} (t : Finset (Bits m n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin (m - 1) => (i, j) ∈ t).card

def expand {m n : ℕ} (u : Point m n) (t : Finset (Bits m n)) : Point m n :=
  fun i => u i + (blockWeight t i : ZMod m)

def shiftAnchor {m n : ℕ} (u : Point m n) (e : Bits m n) : Point m n :=
  fun k => if k = e.1 then u k + 1 else u k

/-- Adding one unused bit translates its coordinate once. -/
theorem expand_insert {m n : ℕ} (u : Point m n) (e : Bits m n)
    (s : Finset (Bits m n)) (he : e ∉ s) :
    expand u (insert e s) = expand (shiftAnchor u e) s := by
  rcases e with ⟨i, j⟩
  funext k
  by_cases hk : k = i
  · subst k
    have hfilter :
        (Finset.univ.filter fun l : Fin (m - 1) => (i, l) ∈ insert (i, j) s) =
          insert j (Finset.univ.filter fun l : Fin (m - 1) => (i, l) ∈ s) := by
      ext l
      simp
    have hj : j ∉ (Finset.univ.filter fun l : Fin (m - 1) => (i, l) ∈ s) := by
      simpa using he
    have hcount : blockWeight (insert (i, j) s) i = blockWeight s i + 1 := by
      unfold blockWeight
      rw [hfilter, Finset.card_insert_of_notMem hj]
    simp [expand, shiftAnchor, hcount, add_assoc, add_comm]
  · simp [expand, blockWeight, shiftAnchor, hk]

/-- The Boolean coefficient on the face s, multiplied by the unit (-1)^s.card. -/
def signedFace {m n : ℕ} (f : Point m n → ZMod m) (s : Finset (Bits m n))
    (u : Point m n) : ZMod m :=
  ∑ t ∈ s.powerset, (-1 : ZMod m) ^ t.card * f (expand u t)

/-- The coefficient on an enlarged face is a difference of two translates. -/
theorem signedFace_insert {m n : ℕ} (f : Point m n → ZMod m) (e : Bits m n)
    (s : Finset (Bits m n)) (he : e ∉ s) (u : Point m n) :
    signedFace f (insert e s) u = signedFace f s u - signedFace f s (shiftAnchor u e) := by
  unfold signedFace
  rw [Finset.sum_powerset_insert he, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply congrArg (fun v : ZMod m =>
    (∑ t ∈ s.powerset, (-1 : ZMod m) ^ t.card * f (expand u t)) + v)
  apply Finset.sum_congr rfl
  intro t ht
  have het : e ∉ t := fun h => he ((Finset.mem_powerset.mp ht) h)
  rw [Finset.card_insert_of_notMem het, pow_succ, expand_insert u e t het]
  ring

/-- For the archived anchored pullback, testing every anchor on faces of size d+1
tests every face of size strictly greater than d. -/
theorem first_shell_iff_all_above {m n : ℕ} (f : Point m n → ZMod m) (d : ℕ) :
    (∀ s : Finset (Bits m n), s.card = d + 1 → ∀ u, signedFace f s u = 0) ↔
      (∀ s : Finset (Bits m n), d < s.card → ∀ u, signedFace f s u = 0) := by
  constructor
  · intro shell s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s he ih =>
      intro hlarge u
      have hc := Finset.card_insert_of_notMem he
      by_cases hfirst : (insert e s).card = d + 1
      · exact shell _ hfirst u
      · have hs : d < s.card := by omega
        rw [signedFace_insert f e s he u, ih hs u, ih hs (shiftAnchor u e), sub_self]
  · intro above s hs u
    exact above s (by omega) u

end
end MO259173.MixedDifference


/-!
Append after LeanBridgeDraft.lean, LocalRepresentationBridge.lean and
MobiusBridge.lean. AnchoredBound and degree use the same predicate and Nat.find
as the archived w05 construction. The proof of existence here uses every bit.
-/

namespace MO259173.MixedDifference

open MO259173.Positive
open scoped Classical BigOperators
noncomputable section

/-- The exact finite-family representation is characterized by its Boolean
coefficients, even for composite positive modulus. -/
theorem represents_iff_signed_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} [NeZero m] (g : Finset ι → ZMod m) (d : ℕ) :
    Represents m d g ↔
      ∀ s : Finset ι, d < s.card → BooleanMobius.signed g s = 0 := by
  constructor
  · intro h s hs
    exact signed_face_zero_of_represents h s hs
  · intro h
    apply represents_of_subset_expansion g
      (fun s => (-1 : ZMod m) ^ s.card * BooleanMobius.signed g s)
    · intro s hs
      rw [h s hs, mul_zero]
    · intro t
      exact (BooleanMobius.reconstruction g t).symm

def AnchoredBound {m n : ℕ} (d : ℕ) (f : Point m n → ZMod m) : Prop :=
  ∀ u : Point m n, Represents m d (fun t => f (expand u t))

private theorem exists_anchored_bound {m n : ℕ} [NeZero m] (f : Point m n → ZMod m) :
    ∃ d, AnchoredBound d f := by
  let S : Finset (Bits m n) := Finset.univ
  refine ⟨S.card, ?_⟩
  intro u
  apply represents_of_dependsOn _ S
  intro x y h
  have hxy : x = y := by
    ext i
    exact h i (Finset.mem_univ i)
  rw [hxy]

def degree {m n : ℕ} [NeZero m] (f : Point m n → ZMod m) : ℕ :=
  Nat.find (exists_anchored_bound f)

theorem degree_le_iff_anchoredBound {m n : ℕ} [NeZero m]
    (f : Point m n → ZMod m) (d : ℕ) :
    degree f ≤ d ↔ AnchoredBound d f := by
  constructor
  · intro h u
    exact (Nat.find_spec (exists_anchored_bound f) u).mono h
  · intro h
    exact Nat.find_min' (exists_anchored_bound f) h

/-- An exact degree test. At every anchor it suffices to examine the faces
of size d+1, including when that layer of the Boolean cube is empty. -/
theorem degree_le_iff_first_shell {m n : ℕ} [NeZero m]
    (f : Point m n → ZMod m) (d : ℕ) :
    degree f ≤ d ↔ ∀ s : Finset (Bits m n),
      s.card = d + 1 → ∀ u : Point m n, signedFace f s u = 0 := by
  rw [degree_le_iff_anchoredBound]
  constructor
  · intro h s hs u
    exact signed_face_zero_of_represents (h u) s (by omega)
  · intro h u
    apply (represents_iff_signed_zero (fun t => f (expand u t)) d).mpr
    intro s hs
    exact (first_shell_iff_all_above f d).mp h s hs u

end
end MO259173.MixedDifference

/-! Append to the compiled degree and first-shell equivalence. -/

namespace MO259173.MixedDifference.ModFour

open MO259173.MixedDifference

/-- The ordered values on the cyclic group of order four are 0, 0, 1, 3. -/
def exampleFunction (u : Point 4 1) : ZMod 4 :=
  if u 0 = 2 then 1 else if u 0 = 3 then 3 else 0

def anchor (a : ZMod 4) : Point 4 1 := fun _ => a

def twoBits : Finset (Bits 4 1) := {(0, 0), (0, 1)}

def allBits : Finset (Bits 4 1) := Finset.univ

theorem two_at_zero : signedFace exampleFunction twoBits (anchor 0) = 1 := by
  decide

theorem three_at_zero : signedFace exampleFunction allBits (anchor 0) = 0 := by
  decide

theorem three_at_one : signedFace exampleFunction allBits (anchor 1) = 2 := by
  decide

/-- Omitting the other anchors would miss the nonzero coefficient of order three. -/
theorem degree_exampleFunction : degree exampleFunction = 3 := by
  have upper : degree exampleFunction ≤ 3 := by
    apply (degree_le_iff_first_shell exampleFunction 3).mpr
    intro s hs
    have hcard := Finset.card_le_univ s
    have hc : Fintype.card (Bits 4 1) = 3 := by decide
    omega
  have lower : ¬ degree exampleFunction ≤ 2 := by
    intro h
    have hz := (degree_le_iff_first_shell exampleFunction 2).mp h allBits
      (by decide) (anchor 1)
    rw [three_at_one] at hz
    exact (by decide : (2 : ZMod 4) ≠ 0) hz
  omega

end MO259173.MixedDifference.ModFour

#eval Lean.versionString
#check @MO259173.MixedDifference.ModFour.degree_exampleFunction
#print axioms MO259173.MixedDifference.ModFour.degree_exampleFunction
#print axioms MO259173.MixedDifference.degree_le_iff_first_shell
