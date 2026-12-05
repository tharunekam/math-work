import OMAReductions.R_mo_364725_R2

/-!
# Signed complements of oriented simplex incidences

We use the order and the integral boundary of the registered MO-364725 statement.
The orientation of a face is weighted by the product of the ambient incidence
signs of its vertices. This is the degree-normalized complement sign of the
chain comparison in Björner and Tancer, *Combinatorial Alexander duality*.
-/

namespace W112.SignedComplement

open OMA.S_mo_364725 OMA.R_mo_364725_R2

abbrev Face (m : ℕ) := Finset (Fin m)
variable {m : ℕ}

/-- Each factor is minus one to the ambient position of the vertex. -/
def weight (s : Face m) : ℤ := ∏ v ∈ s, sgn Finset.univ v

/-- This weight is the signed complement normalized by a degree-only sign:
its exponent is the sum of the zero-based ambient indices of the vertices. -/
theorem weight_eq_index_sum (s : Face m) : weight s = (-1 : ℤ)^(∑ v ∈ s, v.val) := by
  classical
  have ambient (v : Fin m) : sgn Finset.univ v = (-1 : ℤ)^v.val := by
    have interval : (Finset.univ.filter (· < v)) = Finset.Iio v := by ext u; simp
    rw [sgn, interval, Fin.card_Iio]
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | @insert v s hv ih =>
    have hi : weight (insert v s) = sgn Finset.univ v * weight s :=
      Finset.prod_insert hv
    rw [hi, ambient, ih, Finset.sum_insert hv, pow_add]

/-- The original boundary ranks on a face and its complement partition the
ambient rank preceding a vertex. -/
theorem complementary_incidence (s : Face m) (v : Fin m) :
    sgn s v * sgn sᶜ v = sgn Finset.univ v := by
  classical
  let A := s.filter (· < v)
  let B := sᶜ.filter (· < v)
  have sep : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact Finset.mem_compl.mp (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp ha).1
  have union : A ∪ B = Finset.univ.filter (· < v) := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
      Finset.mem_univ, true_and]
    tauto
  have count : (Finset.univ.filter (· < v)).card = A.card + B.card := by
    rw [← union, Finset.card_union_of_disjoint sep]
  change (-1 : ℤ)^A.card * (-1)^B.card = (-1)^(Finset.univ.filter (· < v)).card
  rw [count, pow_add]

theorem weight_square (s : Face m) : weight s * weight s = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | @insert v s hv ih =>
    have ins : weight (insert v s) = sgn Finset.univ v * weight s :=
      Finset.prod_insert hv
    rw [ins]
    calc
      _ = (sgn Finset.univ v * sgn Finset.univ v) * (weight s * weight s) := by ring
      _ = 1 := by rw [sgn_square, ih, one_mul]

/-- On inserting one vertex, a primal incidence becomes the complementary
incidence on deleting that same vertex. This includes the empty simplex. -/
theorem signed_insert (s : Face m) {v : Fin m} (hv : v ∉ s) :
    weight s * sgn (insert v s) v = sgn sᶜ v * weight (insert v s) := by
  classical
  have ins : weight (insert v s) = sgn Finset.univ v * weight s :=
    Finset.prod_insert hv
  rw [sgn_self_insert, ins, ← complementary_incidence s v]
  calc
    weight s * sgn s v = (sgn sᶜ v * sgn sᶜ v) * (weight s * sgn s v) := by
      rw [sgn_square, one_mul]
    _ = sgn sᶜ v * (sgn s v * sgn sᶜ v * weight s) := by ring

/-- The signed transform takes a primal coefficient at the complementary face. -/
def mirror (c : Face m → ℤ) (t : Face m) : ℤ := weight tᶜ * c tᶜ

/-- Augmented simplicial coboundary evaluated at an oriented simplex. -/
def cobd (g : Face m → ℤ) (t : Face m) : ℤ := ∑ v ∈ t, sgn t v * g (t.erase v)

theorem compl_erase (t : Face m) (v : Fin m) : (t.erase v)ᶜ = insert v tᶜ := by
  classical
  ext u
  simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
  tauto

/-- The signed transform intertwines the exact registered boundary and
coboundary in every cardinality, including the augmentation. -/
theorem mirror_boundary (c : Face m → ℤ) (t : Face m) :
    mirror (bd c) t = cobd (mirror c) t := by
  classical
  have back : Finset.univ \ tᶜ = t := by ext v; simp
  unfold mirror bd cobd
  rw [back, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  change weight tᶜ * (sgn (insert v tᶜ) v * c (insert v tᶜ)) =
    sgn t v * (weight (t.erase v)ᶜ * c (t.erase v)ᶜ)
  rw [compl_erase]
  have hi := signed_insert tᶜ (v := v) (by simpa using hv)
  rw [compl_compl] at hi
  calc
    weight tᶜ * (sgn (insert v tᶜ) v * c (insert v tᶜ)) =
        (weight tᶜ * sgn (insert v tᶜ) v) * c (insert v tᶜ) := (mul_assoc _ _ _).symm
    _ = _ := by rw [hi, mul_assoc]

end W112.SignedComplement
