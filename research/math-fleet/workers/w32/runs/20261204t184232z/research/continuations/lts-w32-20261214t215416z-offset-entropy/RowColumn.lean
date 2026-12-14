namespace W32RowColumn
theorem common_displacement (a a' b b' : ℤ) (h : b-a=b'-a') :
    a-a'=b-b' := by omega

theorem eisenstein_norm_product (x y u v : ℤ) :
    (x*u-y*v)^2-(x*u-y*v)*(x*v+y*u-y*v)+(x*v+y*u-y*v)^2 =
      (x^2-x*y+y^2)*(u^2-u*v+v^2) := by ring

theorem eisenstein_norm_nonnegative (x y : ℤ) : 0 ≤ x^2-x*y+y^2 := by
  nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]

theorem eisenstein_norm_zero (x y : ℤ) (h : x^2-x*y+y^2=0) : x=0 ∧ y=0 := by
  have hs : x^2+y^2 ≤ 0 := by nlinarith [sq_nonneg (x-y)]
  have hx : x*x=0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y*y=0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact ⟨mul_self_eq_zero.mp hx, mul_self_eq_zero.mp hy⟩

theorem short_common_chord (M x y : ℤ) (hM : 0<M)
    (hd : M ∣ x^2-x*y+y^2) (hs : x^2-x*y+y^2<M) :
    x=0 ∧ y=0 := by
  apply eisenstein_norm_zero
  apply W32ParallelOffsets.injective_offset_norm_of_chord_bound M 1
  · simpa using hM
  · exact eisenstein_norm_nonnegative x y
  · simpa using hs
  · simpa using hd
end W32RowColumn

namespace W32RowColumnWitness
def A0 : Finset (ℤ × ℤ) := {(-10,-9),(-9,1),(-1,-10),(1,10),(9,-1),(10,9),(-19,-8),(-11,-19)}
def A1 : Finset (ℤ × ℤ) := {(-27,-20),(-20,7),(-7,-27),(7,27),(20,-7),(27,20),(-47,-13),(-34,-47)}
def B0 : Finset (ℤ × ℤ) := {(4,-9),(-9,-13),(13,4),(-13,-4),(9,13),(-4,9),(-5,-22),(17,-5)}
def B1 : Finset (ℤ × ℤ) := {(-9,14),(14,23),(-23,-9),(23,9),(-14,-23),(9,-14),(5,37),(-32,5)}
def A : Finset (ℤ × ℤ) := A0 ∪ A1
def B : Finset (ℤ × ℤ) := B0 ∪ B1
def diff (a b : ℤ × ℤ) : ℤ × ℤ := (b.1-a.1,b.2-a.2)
def sq (a b : ℤ × ℤ) : ℤ := (b.1-a.1)^2-(b.1-a.1)*(b.2-a.2)+(b.2-a.2)^2
def labels : Finset ℤ := (A ×ˢ B).image (fun ab => sq ab.1 ab.2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exact_palette : A.card=16 ∧ B.card=16 ∧ Disjoint A B ∧ labels.card=73 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem four_vector_injections :
    ((A0 ×ˢ B0).image (fun ab => diff ab.1 ab.2)).card=64 ∧
    ((A0 ×ˢ B1).image (fun ab => diff ab.1 ab.2)).card=64 ∧
    ((A1 ×ˢ B0).image (fun ab => diff ab.1 ab.2)).card=64 ∧
    ((A1 ×ˢ B1).image (fun ab => diff ab.1 ab.2)).card=64 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pair_cover :
    (∀ ab ∈ A0 ×ˢ B0, sq ab.1 ab.2 % 7=0) ∧
    (∀ ab ∈ A0 ×ˢ B1, sq ab.1 ab.2 % 13=0) ∧
    (∀ ab ∈ A1 ×ˢ B0, sq ab.1 ab.2 % 19=0) ∧
    (∀ ab ∈ A1 ×ˢ B1, sq ab.1 ab.2 % 31=0) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem primitive : (13:ℤ) ∈ labels ∧ (19:ℤ) ∈ labels ∧ Nat.gcd 13 19=1 := by decide
end W32RowColumnWitness
