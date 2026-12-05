import FleetHelpers.Row8984Geometry

noncomputable section
namespace FleetHelpers.Row8984
open scoped BigOperators
open Finset

def Plain (r : I → I → ℤ) : Prop :=
  ∀ x : I → ℝ, ConeCertificates.generated (castRays r) x →
    (∑ i, x i=1) → CubicForms.score tensor x ≤ 5/9

theorem plain_leaf (r : I → I → ℤ)
    (h : ∀ a b c, 0 ≤ contract (r a) (r b) (r c)) : Plain r :=
  fun x hx hm => cubic_leaf r h x hx hm

theorem plain_split (r u v : I → I → ℤ) (p q : I) (different : p ≠ q)
    (left : ∀ a i, u a i = added r p q a i)
    (right : ∀ a i, v a i = added r q p a i)
    (hu : Plain u) (hv : Plain v) : Plain r := by
  have cast (w : I → I → ℤ) (i j : I) (h : ∀ a k, w a k = added r i j a k) :
      castRays w = ConeSplit.replace (castRays r) i j := by
    funext a k
    by_cases ha : a=i <;> simp [castRays,h,added,ConeSplit.replace,ha]
  intro x hx hm
  rcases ConeSplit.covers (castRays r) p q different x hx with a|a
  · rw [← cast u p q left] at a
    exact hu x a hm
  · rw [← cast v q p right] at a
    exact hv x a hm

def restrictFace (r : I → I → ℤ) (z a i : I) : ℤ := if r a z=0 then r a i else 0

/-- Every ray with positive z-coordinate has zero coefficient in a nonnegative
decomposition of a point on the z=0 face. -/
theorem generated_face (r : I → I → ℤ) (z : I) (nonnegative : ∀ a, 0 ≤ r a z)
    (x : I → ℝ) (hz : x z=0) (h : ConeCertificates.generated (castRays r) x) :
    ConeCertificates.generated (castRays (restrictFace r z)) x := by
  obtain ⟨a,nn,rep⟩ := h
  have atz := congrFun rep z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,castRays,hz] at atz
  have each (k : I) : 0 ≤ a k * (r k z : ℝ) := mul_nonneg (nn k) (by exact_mod_cast nonnegative k)
  have vanish (k : I) (nz : r k z ≠ 0) : a k=0 := by
    have single := Finset.single_le_sum (f:=fun i => a i * (r i z : ℝ))
      (fun i _ => each i) (Finset.mem_univ k)
    have prod : a k*(r k z : ℝ)=0 := le_antisymm (by linarith only [single,atz]) (each k)
    exact (mul_eq_zero.mp prod).resolve_right (by exact_mod_cast nz)
  refine ⟨a,nn,?_⟩
  rw [rep]
  apply Finset.sum_congr rfl
  intro k _
  by_cases nz : r k z=0
  · have eqv : castRays r k = castRays (restrictFace r z) k := by funext i; simp [castRays,restrictFace,nz]
    rw [eqv]
  · simp [vanish k nz]

/-- A map between the generator labels transports nonnegative combinations. -/
theorem generated_map (r u : I → I → ℤ) (f : I → I)
    (same : ∀ a i, u a i = r (f a) i) (x : I → ℝ)
    (h : ConeCertificates.generated (castRays u) x) :
    ConeCertificates.generated (castRays r) x := by
  obtain ⟨a,nn,rep⟩ := h
  let b (j : I) := ∑ i, if f i=j then a i else 0
  have bn (j : I) : 0 ≤ b j := Finset.sum_nonneg (fun i _ => by split <;> first | exact nn i | rfl)
  refine ⟨b,bn,?_⟩
  rw [rep]
  calc
    _ = ∑ i, ∑ j, (if f i=j then a i else 0) • castRays r j := by
      apply Finset.sum_congr rfl
      intro i _
      have eqv : castRays u i = castRays r (f i) := by funext k; simp [castRays,same]
      simp [ite_smul,eqv]
    _ = ∑ j, ∑ i, (if f i=j then a i else 0) • castRays r j := Finset.sum_comm
    _ = _ := by simp only [b,Finset.sum_smul]
end FleetHelpers.Row8984
