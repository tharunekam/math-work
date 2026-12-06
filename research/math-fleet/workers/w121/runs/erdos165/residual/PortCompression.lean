import Mathlib

namespace Erdos165.PortCompression

def graftRel {V W : Type*} (E : V → V → Prop) (K : W → W → Prop)
    (T : V → Prop) (P : W → Prop) : Sum V W → Sum V W → Prop
  | .inl x, .inl y => E x y
  | .inr x, .inr y => K x y
  | .inl x, .inr y => T x ∧ P y
  | .inr x, .inl y => T y ∧ P x

/-- Complete attachment of two independent ports preserves triangle-freeness. -/
theorem graft_triangleFree {V W : Type*}
    (E : V → V → Prop) (K : W → W → Prop) (T : V → Prop) (P : W → Prop)
    (hE : ∀ x y z, ¬ (E x y ∧ E y z ∧ E z x))
    (hK : ∀ x y z, ¬ (K x y ∧ K y z ∧ K z x))
    (hT : ∀ x y, T x → T y → ¬ E x y)
    (hP : ∀ x y, P x → P y → ¬ K x y) :
    ∀ x y z, ¬ (graftRel E K T P x y ∧ graftRel E K T P y z ∧
      graftRel E K T P z x) := by
  intro x y z
  rintro ⟨hxy, hyz, hzx⟩
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp only [graftRel] at hxy hyz hzx
  · exact hE x y z ⟨hxy, hyz, hzx⟩
  · exact hT x y hzx.1 hyz.1 hxy
  · exact hT z x hyz.1 hxy.1 hzx
  · exact hP y z hxy.2 hzx.2 hyz
  · exact hT y z hxy.1 hzx.1 hyz
  · exact hP z x hyz.2 hxy.2 hzx
  · exact hP x y hzx.2 hyz.2 hxy
  · exact hK x y z ⟨hxy, hyz, hzx⟩

def Avoids {V : Type*} (I : Finset V) (T : V → Prop) : Prop :=
  ∀ x ∈ I, ¬ T x

def Compatible {V W : Type*} (I : Finset V) (J : Finset W)
    (T : V → Prop) (P : W → Prop) : Prop :=
  ∀ x ∈ I, ∀ y ∈ J, ¬ (T x ∧ P y)

/-- A cross-independent pair either avoids the exterior boundary or avoids
the gadget port. This is the exact two-case decomposition. -/
theorem compatible_iff {V W : Type*} (I : Finset V) (J : Finset W)
    (T : V → Prop) (P : W → Prop) :
    Compatible I J T P ↔ Avoids I T ∨ Avoids J P := by
  classical
  constructor
  · intro h
    by_cases ht : Avoids I T
    · exact Or.inl ht
    · right
      intro y hy hp
      apply ht
      intro x hx htx
      exact h x hx y hy ⟨htx, hp⟩
  · intro h x hx y hy hp
    rcases h with ht | ht
    · exact ht x hx hp.1
    · exact ht y hy hp.2

/-- With witnesses attaining the four separate ranks, the maximum rank
of the graft is exactly the larger of the two sums. -/
theorem exact_port_cap {V W : Type*} (T : V → Prop) (P : W → Prop)
    (oldInd : Finset V → Prop) (newInd : Finset W → Prop)
    (q b r s A : ℕ)
    (hq : ∀ I, oldInd I → Avoids I T → I.card ≤ q)
    (hb : ∀ I, oldInd I → I.card ≤ b)
    (hr : ∀ J, newInd J → J.card ≤ r)
    (hs : ∀ J, newInd J → Avoids J P → J.card ≤ s)
    (wq : ∃ I, oldInd I ∧ Avoids I T ∧ I.card = q)
    (wb : ∃ I, oldInd I ∧ I.card = b)
    (wr : ∃ J, newInd J ∧ J.card = r)
    (ws : ∃ J, newInd J ∧ Avoids J P ∧ J.card = s) :
    (∀ I J, oldInd I → newInd J → Compatible I J T P →
      I.card + J.card ≤ A) ↔ q + r ≤ A ∧ b + s ≤ A := by
  constructor
  · intro h
    obtain ⟨I, hI, hIT, hIc⟩ := wq
    obtain ⟨J, hJ, hJc⟩ := wr
    obtain ⟨I', hI', hIc'⟩ := wb
    obtain ⟨J', hJ', hJP', hJc'⟩ := ws
    have h1 := h I J hI hJ ((compatible_iff I J T P).2 (Or.inl hIT))
    have h2 := h I' J' hI' hJ' ((compatible_iff I' J' T P).2 (Or.inr hJP'))
    omega
  · rintro ⟨h1, h2⟩ I J hI hJ hc
    rcases (compatible_iff I J T P).1 hc with ht | hp
    · have hi := hq I hI ht
      have hj := hr J hJ
      omega
    · have hi := hb I hI
      have hj := hs J hJ hp
      omega

/-- Algebraic port capacities after an overshooting rank deletion. -/
theorem overshoot_caps (a r q b t u A p s : ℕ)
    (ha : q+r=a) (hb : b+u=a) (ht : A+t=a)
    (hu : t≤u) (hr : u≤r) (hp : p=r-t) (hs : s=u-t) :
    q+p=A ∧ b+s=A ∧ s≤p := by omega

/-- On an induced complement path the two edge ports cover every
independent selection: the two endpoints cannot both be selected. -/
theorem path_pair_cover (x y z : Bool) (h : ¬ (x = true ∧ z = true)) :
    (if x then 1 else 0 : ℕ) + (if y then 1 else 0) + (if z then 1 else 0)
      ≤ (if x || y then 1 else 0) + (if y || z then 1 else 0) := by
  cases x <;> cases y <;> cases z <;> simp_all

/-- Recovering gadget vertices is charged against the rank-extremal gap. -/
theorem recovered_port_budget (n B gadget m : ℕ)
    (hB : B ≤ n) (horder : n - B + gadget ≤ m) :
    n + gadget ≤ m + B := by omega

end Erdos165.PortCompression

#print axioms Erdos165.PortCompression.graft_triangleFree
#print axioms Erdos165.PortCompression.compatible_iff
#print axioms Erdos165.PortCompression.exact_port_cap
#print axioms Erdos165.PortCompression.overshoot_caps
#print axioms Erdos165.PortCompression.path_pair_cover
#print axioms Erdos165.PortCompression.recovered_port_budget
