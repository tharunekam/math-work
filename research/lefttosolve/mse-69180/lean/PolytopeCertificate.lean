import ConvexCertificate

namespace PerkelCertificate

structure GVec where
  x : Golden
  y : Golden
  z : Golden
  deriving DecidableEq, Repr

abbrev Point := Fin 3 → ℝ

namespace GVec

def add (u v : GVec) : GVec := ⟨u.x.add v.x, u.y.add v.y, u.z.add v.z⟩
def neg (u : GVec) : GVec := ⟨u.x.neg, u.y.neg, u.z.neg⟩
def sub (u v : GVec) : GVec := add u (neg v)
def smul (a : Golden) (v : GVec) : GVec := ⟨a.mul v.x, a.mul v.y, a.mul v.z⟩
def dot (u v : GVec) : Golden := ((u.x.mul v.x).add (u.y.mul v.y)).add (u.z.mul v.z)
def cross (u v : GVec) : GVec :=
  ⟨(u.y.mul v.z).sub (u.z.mul v.y),
   (u.z.mul v.x).sub (u.x.mul v.z),
   (u.x.mul v.y).sub (u.y.mul v.x)⟩

noncomputable def eval (v : GVec) : Point := ![v.x.eval, v.y.eval, v.z.eval]

noncomputable def linear (n : GVec) : Point →ₗ[ℝ] ℝ where
  toFun p := n.x.eval * p 0 + n.y.eval * p 1 + n.z.eval * p 2
  map_add' a b := by simp only [Pi.add_apply]; ring
  map_smul' a b := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem linear_eval (n v : GVec) : linear n (eval v) = Golden.eval (dot n v) := by
  simp [linear, eval, dot]

end GVec

def points (vs : List GVec) : Set Point := GVec.eval '' {v | v ∈ vs}
noncomputable def hull (vs : List GVec) : Set Point := convexHull ℝ (points vs)

def value (n : GVec) (c : Golden) (v : GVec) : Golden := (n.dot v).add c

@[simp] theorem value_eval (n : GVec) (c : Golden) (v : GVec) :
    (value n c v).eval = n.linear v.eval + c.eval := by simp [value]

def Lower (vs : List GVec) (n : GVec) (c : Golden) : Prop :=
  ∀ v ∈ vs, Golden.Nonnegative (value n c v)
def StrictLower (vs : List GVec) (n : GVec) (c : Golden) : Prop :=
  ∀ v ∈ vs, Golden.Positive (value n c v)
def Support (vs cap : List GVec) (n : GVec) (c : Golden) : Prop :=
  ∀ v ∈ vs, Golden.Nonnegative (value n c v) ∧
    (Golden.Positive (value n c v) ∨ v ∈ cap)

instance (vs : List GVec) (n : GVec) (c : Golden) : Decidable (Lower vs n c) :=
  inferInstanceAs (Decidable (∀ v ∈ vs, _))
instance (vs : List GVec) (n : GVec) (c : Golden) : Decidable (StrictLower vs n c) :=
  inferInstanceAs (Decidable (∀ v ∈ vs, _))
instance (vs cap : List GVec) (n : GVec) (c : Golden) : Decidable (Support vs cap n c) :=
  inferInstanceAs (Decidable (∀ v ∈ vs, _))

theorem mem_points {v : GVec} {vs : List GVec} (h : v ∈ vs) : v.eval ∈ points vs :=
  ⟨v, h, rfl⟩

theorem mem_hull {v : GVec} {vs : List GVec} (h : v ∈ vs) : v.eval ∈ hull vs :=
  subset_convexHull ℝ _ (mem_points h)

theorem hull_mono {a b : List GVec} (h : ∀ v ∈ a, v ∈ b) : hull a ⊆ hull b := by
  apply convexHull_mono
  rintro x ⟨v, hv, rfl⟩
  exact mem_points (h v hv)

theorem support_sound {vs cap : List GVec} {n : GVec} {c : Golden}
    (h : Support vs cap n c) :
    ∀ x ∈ points vs, 0 ≤ n.linear x + c.eval ∧
      (n.linear x + c.eval = 0 → x ∈ hull cap) := by
  rintro x ⟨v, hv, rfl⟩
  obtain ⟨h0, hp | hcap⟩ := h v hv
  · have h0' := Golden.nonnegative_sound _ h0
    have hp' := Golden.positive_sound _ hp
    rw [value_eval] at h0' hp'
    exact ⟨h0', fun he => False.elim (by linarith only [hp', he])⟩
  · exact ⟨by simpa only [value_eval] using Golden.nonnegative_sound _ h0,
      fun _ => mem_hull hcap⟩

theorem lower_sound {vs : List GVec} {n : GVec} {c : Golden} (h : Lower vs n c) :
    ∀ x ∈ points vs, 0 ≤ n.linear x + c.eval := by
  rintro x ⟨v, hv, rfl⟩
  simpa only [value_eval] using Golden.nonnegative_sound _ (h v hv)

@[simp] theorem linear_neg (n : GVec) (v : Point) : n.neg.linear v = -n.linear v := by
  simp [GVec.neg, GVec.linear]
  ring

theorem separated_hulls {a b : List GVec} {n : GVec} {c : Golden}
    (ha : Lower a n c) (hb : StrictLower b n.neg c.neg) : Disjoint (hull a) (hull b) := by
  apply hull_disjoint_of_support n.linear c.eval (lower_sound ha)
  rintro x ⟨v, hv, rfl⟩
  have hh := Golden.positive_sound _ (hb v hv)
  simp only [value_eval, linear_neg, Golden.eval_neg] at hh
  linarith only [hh]

theorem incident_hulls {a b cap : List GVec} {n : GVec} {c : Golden}
    (ha : Support a cap n c) (hb : Lower b n.neg c.neg) :
    hull a ∩ hull b ⊆ hull cap := by
  apply hull_inter_subset_joint n.linear c.eval (convex_convexHull ℝ (points cap))
    (support_sound ha)
  intro x hx
  have hh := lower_sound hb x hx
  simp only [linear_neg, Golden.eval_neg] at hh
  linarith only [hh]

theorem attachment_hulls {a b cap : List GVec} {n : GVec} {c : Golden}
    (ha : Support a cap n c) (hb : Lower b n.neg c.neg)
    (hca : ∀ v ∈ cap, v ∈ a) (hcb : ∀ v ∈ cap, v ∈ b) :
    hull a ∩ hull b = hull cap := by
  apply Set.Subset.antisymm (incident_hulls ha hb)
  intro x hx
  exact ⟨hull_mono hca hx, hull_mono hcb hx⟩

end PerkelCertificate
