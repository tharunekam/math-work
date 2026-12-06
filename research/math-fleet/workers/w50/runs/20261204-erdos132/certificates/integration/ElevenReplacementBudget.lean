import ElevenTriangleGluing
import ExtensionAnchors

namespace Erdos132.ElevenReplacementBudget

open Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.ElevenTriangleCards
open Erdos132.TenDeletionTransport (Model)

def maxSpokes : ℕ → ℕ
  | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 2
  | 10 => 6 | 11 => 5 | 12 => 4 | 13 => 3 | 14 => 4 | _ => 0

def total (d : Table) (c : C) : ℕ :=
  Fintype.card {p : V×V // p.1≠p.2 ∧ label d p.1 p.2=c} / 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem model_spokes : ∀ (m : C) (a : V) (c : C),
    degree (Model m) a c ≤ maxSpokes (internalCount (Model m) a c) := by decide

/-- The two exit sites may be equal.  Only the ninth-root table with
degree two in every colour can survive every popular-colour bound. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem model_budget : ∀ (m : C) (a b : V),
    (∀ x c, degree (Model m) x c=2) ∨
      ∃ c, total (Model m) c+maxSpokes (internalCount (Model m) a c)+
        maxSpokes (internalCount (Model m) b c)+1≤11 := by decide

/-- Every eight-site deletion of the regular table retains a monochromatic
triangle, providing three noncollinear common anchors. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem model_triangle : ∀ (m : C) (z : V), (∀ v c, degree (Model m) v c=2) →
    ∃ a b c : V, a≠z ∧ b≠z ∧ c≠z ∧ a≠b ∧ a≠c ∧ b≠c ∧
      label (Model m) a b=label (Model m) a c ∧
        label (Model m) a b=label (Model m) b c := by decide

theorem physical (d : Table) (rd : Realizable d) (a b : V) :
    (∀ c, degree d a c ≤ maxSpokes (internalCount d a c)) ∧
    ((∀ x c, degree d x c=2) ∨
      ∃ c, total d c+maxSpokes (internalCount d a c)+maxSpokes (internalCount d b c)+1≤11) := by
  obtain ⟨m,⟨h⟩⟩ := NineTenComplete.classify d rd
  let v := Equiv.ofBijective h.site (Finite.injective_iff_bijective.mp h.site.injective)
  let u := Equiv.ofBijective h.colour (Finite.injective_iff_bijective.mp h.colour.injective)
  obtain ⟨x,rfl⟩ := v.surjective a
  obtain ⟨y,rfl⟩ := v.surjective b
  constructor
  · intro c
    obtain ⟨r,rfl⟩ := u.surjective c
    rw [← degree_transport h x r, ← internal_transport h x r]
    exact model_spokes m x r
  · rcases model_budget m x y with reg | ⟨r,cap⟩
    · left
      intro a b
      obtain ⟨i,rfl⟩ := v.surjective a
      obtain ⟨j,rfl⟩ := u.surjective b
      exact (degree_transport h i j).symm.trans (reg i j)
    · right
      refine ⟨u r,?_⟩
      have mass : total (Model m) r = total d (u r) :=
        multiplicity_eq_of_relabelling v u h.edges r
      rw [←mass,←internal_transport h x r,←internal_transport h y r]
      exact cap

theorem triangle (d : Table) (rd : Realizable d) (z : V) (reg : ∀ v c, degree d v c=2) :
    ∃ a b c : V, a≠z ∧ b≠z ∧ c≠z ∧ a≠b ∧ a≠c ∧ b≠c ∧
      label d a b=label d a c ∧ label d a b=label d b c := by
  obtain ⟨m,⟨h⟩⟩ := NineTenComplete.classify d rd
  let v := Equiv.ofBijective h.site (Finite.injective_iff_bijective.mp h.site.injective)
  obtain ⟨old,rfl⟩ := v.surjective z
  have regular (x : V) (r : C) : degree (Model m) x r=2 :=
    (degree_transport h x r).trans (reg _ _)
  obtain ⟨a,b,c,az,bz,cz,ab,ac,bc,left,right⟩ := model_triangle m old regular
  refine ⟨h.site a,h.site b,h.site c,h.site.injective.ne az,h.site.injective.ne bz,
    h.site.injective.ne cz,h.site.injective.ne ab,h.site.injective.ne ac,h.site.injective.ne bc,?_,?_⟩
  · rw [h.edges a b ab,h.edges a c ac,left]
  · rw [h.edges a b ab,h.edges b c bc,right]

/-- Equal distances to the three vertices of an equilateral triangle determine
a point in the plane uniquely. -/
theorem equilateral_pins {a b c x y : Plane} (ab : a≠b)
    (ac : sqDist a b=sqDist a c) (bc : sqDist a b=sqDist b c)
    (atA : sqDist x a=sqDist y a) (atB : sqDist x b=sqDist y b)
    (atC : sqDist x c=sqDist y c) : x=y := by
  have nz : ExtensionAnchors.det a b c≠0 := by
    apply ExtensionAnchors.noncollinear_of_heron
    rw [←ac,←bc]
    have positive := sqDist_pos ab
    unfold ExtensionAnchors.heron
    intro zero
    nlinarith only [zero,sq_pos_of_pos positive]
  calc
    x = ExtensionAnchors.reconstruct a b c (sqDist x a) (sqDist x b) (sqDist x c) :=
      ExtensionAnchors.reconstruct_actual x a b c nz
    _ = ExtensionAnchors.reconstruct a b c (sqDist y a) (sqDist y b) (sqDist y c) := by rw [atA,atB,atC]
    _ = y := (ExtensionAnchors.reconstruct_actual y a b c nz).symm

/-- Two 2-regular four-distance completions of the same eight physical sites
have the same ninth point. Each old vertex has one uniquely missing colour,
and a retained equilateral triple determines the physical location. -/
theorem unique_regular_completion (d e : Table) (z : V) (rd : Realizable d)
    (first second : V → Plane) (inj : Function.Injective first)
    (radius : C → ℝ) (rinj : Function.Injective radius)
    (common : ∀ x, x≠z → first x=second x)
    (metric₁ : ∀ x y, x≠y → sqDist (first x) (first y)=radius (label d x y))
    (metric₂ : ∀ x y, x≠y → sqDist (second x) (second y)=radius (label e x y))
    (reg₁ : ∀ v c, degree d v c=2) (reg₂ : ∀ v c, degree e v c=2) :
    first z=second z := by
  have old (x y : V) (ne : x≠y) (xz : x≠z) (yz : y≠z) : label d x y=label e x y := by
    apply rinj
    rw [←metric₁ x y ne,←metric₂ x y ne,common x xz,common y yz]
  have pinned (x : V) (xz : x≠z) : sqDist (first z) (first x)=sqDist (second z) (first x) := by
    have lbl := ElevenTriangleGluing.spoke_eq d e x z xz
      (fun y yx yz => old x y yx.symm xz yz)
      (fun c => (reg₁ x c).trans (reg₂ x c).symm)
    have eq := (metric₁ x z xz).trans ((congrArg radius lbl).trans (metric₂ x z xz).symm)
    rw [←common x xz] at eq
    simpa only [sqDist,dist_comm (first z) (first x),dist_comm (second z) (first x)] using eq
  obtain ⟨a,b,c,az,bz,cz,ab,ac,bc,l,r⟩ := triangle d rd z reg₁
  exact equilateral_pins (inj.ne ab)
    ((metric₁ a b ab).trans ((congrArg radius l).trans (metric₁ a c ac).symm))
    ((metric₁ a b ab).trans ((congrArg radius r).trans (metric₁ b c bc).symm))
    (pinned a az) (pinned b bz) (pinned c cz)

end Erdos132.ElevenReplacementBudget

#print axioms Erdos132.ElevenReplacementBudget.model_spokes
#print axioms Erdos132.ElevenReplacementBudget.model_budget
#print axioms Erdos132.ElevenReplacementBudget.model_triangle
#print axioms Erdos132.ElevenReplacementBudget.physical
#print axioms Erdos132.ElevenReplacementBudget.triangle
#print axioms Erdos132.ElevenReplacementBudget.equilateral_pins
#print axioms Erdos132.ElevenReplacementBudget.unique_regular_completion
