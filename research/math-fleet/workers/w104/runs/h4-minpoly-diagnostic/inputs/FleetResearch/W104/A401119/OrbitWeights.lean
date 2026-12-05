import Init

set_option autoImplicit false

namespace A401119.OrbitWeights

universe u v
variable {A : Type u} {B : Type v}

/-- Iterate, with the seed at time zero. -/
def iterate (σ : A → A) (x : A) : Nat → A
  | 0 => x
  | n+1 => σ (iterate σ x n)

/-- The finite Frobenius orbit segment, written in reverse order. -/
def segment (σ : A → A) (x : A) : Nat → List A
  | 0 => []
  | n+1 => iterate σ x n :: segment σ x n

theorem iterate_add (σ : A → A) (x : A) (m n : Nat) :
    iterate σ x (m+n) = iterate σ (iterate σ x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg σ ih

theorem segment_add (σ : A → A) (x : A) (m n : Nat) :
    segment σ x (m+n) = segment σ (iterate σ x m) n ++ segment σ x m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change iterate σ x (m+n) :: segment σ x (m+n) =
      iterate σ (iterate σ x m) n :: (segment σ (iterate σ x m) n ++ segment σ x m)
    rw [iterate_add, ih]

theorem iterate_map (σ : A → A) (τ : B → B) (f : A → B)
    (h : ∀ x, f (σ x) = τ (f x)) (x : A) (n : Nat) :
    f (iterate σ x n) = iterate τ (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, h, ih]

theorem segment_map (σ : A → A) (τ : B → B) (f : A → B)
    (h : ∀ x, f (σ x) = τ (f x)) (x : A) (n : Nat) :
    (segment σ x n).map f = segment τ (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [segment, List.map_cons, iterate_map σ τ f h, ih]

theorem period_multiple (τ : B → B) (b : B) (r k : Nat)
    (h : iterate τ b r = b) : iterate τ b (k*r) = b := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => rw [Nat.succ_mul, iterate_add, ih, h]

/-- The first positive period of the image divides any period of the source;
the divisibility used in the degree-ratio formula follows from equivariance. -/
theorem image_period_dvd_source (σ : A → A) (τ : B → B) (f : A → B)
    (heq : ∀ y, f (σ y) = τ (f y)) (x : A) (s r : Nat) (hr : 0 < r)
    (hs : iterate σ x s = x) (hfix : iterate τ (f x) r = f x)
    (hmin : ∀ t, 0 < t → t < r → iterate τ (f x) t ≠ f x) :
    r ∣ s := by
  have hs' : iterate τ (f x) s = f x := by rw [← iterate_map σ τ f heq, hs]
  have hmod : iterate τ (f x) (s%r) = f x := by
    have h := Nat.div_add_mod s r
    rw [Nat.mul_comm r] at h
    rw [← h, iterate_add, period_multiple τ (f x) r (s/r) hfix] at hs'
    exact hs'
  apply Nat.dvd_of_mod_eq_zero
  by_cases hn : s % r = 0
  · exact hn
  · exact False.elim (hmin (s%r) (Nat.pos_of_ne_zero hn) (Nat.mod_lt s hr) hmod)

theorem count_segment_multiple [DecidableEq B] (τ : B → B) (b z : B)
    (r k : Nat) (h : iterate τ b r = b) :
    (segment τ b (k*r)).count z = k * (segment τ b r).count z := by
  induction k with
  | zero => simp [segment]
  | succ k ih =>
    rw [Nat.succ_mul, segment_add, period_multiple τ b r k h,
      List.count_append, ih, Nat.succ_mul, Nat.add_comm]

private theorem count_nodup [DecidableEq B] (l : List B) (b : B)
    (h : l.Nodup) (hb : b ∈ l) : l.count b = 1 := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    have hn := List.nodup_cons.mp h
    by_cases he : c=b
    · subst c
      simp [List.count_eq_zero_of_not_mem hn.1]
    · have hm := (List.mem_cons.mp hb).resolve_left (Ne.symm he)
      simp [he, ih hn.2 hm]

/-- Each output conjugate receives exactly s/r members of a source orbit of
degree s, if its primitive image orbit has degree r. The hypotheses concern
equivariance and periodicity; they contain no input-fibre cardinality. -/
theorem count_orbit [DecidableEq B] (σ : A → A) (τ : B → B) (f : A → B)
    (h : ∀ x, f (σ x) = τ (f x)) (x : A) (z : B) (s r : Nat)
    (hr : r ∣ s) (hfix : iterate τ (f x) r = f x)
    (hdistinct : (segment τ (f x) r).Nodup) :
    ((segment σ x s).map f).count z =
      (if z ∈ segment τ (f x) r then s/r else 0) := by
  have hw := count_segment_multiple τ (f x) z r (s/r) hfix
  rw [Nat.div_mul_cancel hr] at hw
  rw [segment_map σ τ f h, hw]
  by_cases hz : z ∈ segment τ (f x) r
  · rw [if_pos hz, count_nodup _ _ hdistinct hz, Nat.mul_one]
  · rw [if_neg hz, List.count_eq_zero_of_not_mem hz, Nat.mul_zero]

structure SourceOrbit (A : Type u) where
  seed : A
  degree : Nat
  imageDegree : Nat

def Valid (τ : B → B) (f : A → B) (p : SourceOrbit A) : Prop :=
  p.imageDegree ∣ p.degree ∧
  iterate τ (f p.seed) p.imageDegree = f p.seed ∧
  (segment τ (f p.seed) p.imageDegree).Nodup

def weight [DecidableEq B] (τ : B → B) (f : A → B) (p : SourceOrbit A) (b : B) : Nat :=
  if b ∈ segment τ (f p.seed) p.imageDegree then p.degree/p.imageDegree else 0

/-- The multiplicity in an arbitrary union of complete source Frobenius
orbits is precisely the arithmetic sum of degree ratios above the target.
Distinctness and coverage of a field parametrization can be applied separately. -/
theorem count_all_orbits [DecidableEq B] (σ : A → A) (τ : B → B) (f : A → B)
    (heq : ∀ y, f (σ y) = τ (f y)) (z : B) (ps : List (SourceOrbit A))
    (hvalid : ∀ p ∈ ps, Valid τ f p) :
    ((ps.flatMap fun p => segment σ p.seed p.degree).map f).count z =
      (ps.map fun p => weight τ f p z).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hvalid p (by simp)
    have htail : ∀ t ∈ ps, Valid τ f t := fun t ht => hvalid t (by simp [ht])
    simp only [List.flatMap_cons, List.map_append, List.count_append,
      List.map_cons, List.sum_cons]
    rw [ih htail]
    exact congrArg (fun c => c + (ps.map fun t => weight τ f t z).sum)
      (count_orbit σ τ f heq p.seed z p.degree p.imageDegree hp.1 hp.2.1 hp.2.2)

#print axioms image_period_dvd_source
#print axioms count_all_orbits

end A401119.OrbitWeights
