import lemmas.PrimitiveCrtCoordinates

namespace PrimitiveSelector
open SunPrimitiveCrtCoordinates

/-- One weighted norm condition and local representatives satisfying it. -/
structure WeightedNormRow where
  modulus : Nat
  weight : Nat
  target : Nat
  a : Int
  b : Int

def WeightedNormRow.Valid (r : WeightedNormRow) : Prop :=
  (r.modulus : Int) ∣ (r.target : Int) - (r.weight : Int)*(9+r.a^2+r.b^2)

def WeightedNormRow.residue (r : WeightedNormRow) : Residue := ⟨r.modulus,r.a,r.b⟩

private theorem coprime_prod {m : Nat} (ms : List Nat)
    (all : ∀ a ∈ ms, m.Coprime a) : m.Coprime ms.prod := by
  induction ms with
  | nil => exact Nat.coprime_one_right _
  | cons a ms ih =>
    exact (all a (by simp)).mul_right (ih (by intro b hb; exact all b (by simp [hb])))

private theorem system (rs : List WeightedNormRow) (pos : ∀ r ∈ rs, 0 < r.modulus)
    (pair : (rs.map WeightedNormRow.modulus).Pairwise Nat.Coprime) :
    CoprimeSystem ((rs.map WeightedNormRow.modulus).prod : Int) (rs.map WeightedNormRow.residue) := by
  induction rs with
  | nil => exact CoprimeSystem.nil
  | cons r rs ih =>
    obtain ⟨single, rest⟩ := List.pairwise_cons.mp pair
    have prior := ih (by intro s hs; exact pos s (by simp [hs])) rest
    have insert := add_coprime _ r.modulus _ r.a r.b prior (pos r (by simp))
      (coprime_prod _ single).symm
    simpa only [List.map_cons, List.prod_cons, Int.natCast_mul, Int.mul_comm,
      WeightedNormRow.residue] using insert

theorem WeightedNormRow.transport {r : WeightedNormRow} {x y : Nat} (valid : r.Valid)
    (fit : Fits r.residue x y) :
    r.weight*(9+x^2+y^2)%r.modulus = r.target%r.modulus := by
  have equalNorm := norm_preserved (t:=r.a^2+r.b^2) fit (by simp [WeightedNormRow.residue])
  obtain ⟨d,hd⟩ := equalNorm
  obtain ⟨e,he⟩ := valid
  change r.a^2+r.b^2-((x:Int)^2+(y:Int)^2)=(r.modulus:Int)*d at hd
  have div : (r.modulus:Int) ∣ (r.target:Int)-(r.weight:Int)*(9+(x:Int)^2+(y:Int)^2) :=
    ⟨e+(r.weight:Int)*d, by grind⟩
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp div)
  apply Int.ofNat_inj.mp
  have c9 : ((9 : Nat) : Int) = (9 : Int) := rfl
  simpa only [c9,Int.natCast_emod,Int.natCast_mul,Int.natCast_add,Int.natCast_pow] using eq.symm

/-- Simultaneous weighted norm congruences, with the exact product of the local
moduli as spacing and natural representatives in the chosen rectangle. -/
theorem weighted_norm_crt (rs : List WeightedNormRow) (B : Nat)
    (pos : ∀ r ∈ rs, 0 < r.modulus)
    (pair : (rs.map WeightedNormRow.modulus).Pairwise Nat.Coprime)
    (valid : ∀ r ∈ rs, r.Valid) :
    ∃ x y : Nat, B ≤ x ∧ x < B + (rs.map WeightedNormRow.modulus).prod ∧
      y < (rs.map WeightedNormRow.modulus).prod ∧
      ∀ r ∈ rs, r.weight*(9+x^2+y^2)%r.modulus = r.target%r.modulus := by
  obtain ⟨x,y,hx,hxx,hy,fit⟩ := bounded_naturals (system rs pos pair) B
  refine ⟨x,y,hx,hxx,hy,?_⟩
  intro r hr
  exact WeightedNormRow.transport (valid r hr) (fit _ (List.mem_map.mpr ⟨r,hr,rfl⟩))

#print axioms WeightedNormRow.transport
#print axioms weighted_norm_crt

end PrimitiveSelector
