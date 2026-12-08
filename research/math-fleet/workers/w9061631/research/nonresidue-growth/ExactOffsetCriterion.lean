import FixedCubicStructure

/-! Exact local obstruction for x = 4n at modulus 19. The seven registered
rows have eight maximal sets of divisor residues; row one has two choices. -/
namespace Sierpinski.FixedCubic
open OffsetNineteen

def palette (r : ℕ) (second : Bool) : List ℕ :=
  match r with
  | 1 => if second then [1,7,11] else [1,2,4,5,8,10,12]
  | 2 => [1,2,4,5,8,10]
  | 7 | 11 => [1,7,11]
  | 8 => [1,2,4,8]
  | 10 => [1,2,4,5,10,12]
  | 12 => [1,5,10,12]
  | _ => []

private def scale (i : Fin 3) := ([1,2,4] : List ℕ)[i.val]!

private theorem scale_dvd : ∀ i : Fin 3, scale i ∣ 4 := by decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
private theorem mixed_tables : ∀ c a e : Fin 19, c.val∈([7,11] : List ℕ) →
    a.val∈([2,4,5,8,10,12] : List ℕ) → a.val*e.val%19=1 →
    ∃ i j : Fin 3, ∃ b : Bool, (scale i*c.val+scale j*(if b then a.val else e.val))%19=0 := by
  decide +kernel

private theorem separate {p n : ℕ} (hn : n%19=1) (fail : ¬hit p n) {a c : ℕ}
    (ha : a∣n) (hc : c∣n) (ha' : a%19∈([2,4,5,8,10,12] : List ℕ)) :
    c%19∉([7,11] : List ℕ) := by
  intro hc'
  obtain ⟨e,he⟩ := ha
  have he' : e∣n := ⟨a,he.trans (Nat.mul_comm _ _)⟩
  have hmod : a%19*(e%19)%19=1 := (Nat.mul_mod _ _ _).symm.trans (he ▸ hn)
  obtain ⟨i,j,b,h⟩ := mixed_tables ⟨c%19,Nat.mod_lt _ (by decide)⟩
    ⟨a%19,Nat.mod_lt _ (by decide)⟩ ⟨e%19,Nat.mod_lt _ (by decide)⟩ hc' ha' hmod
  let v := if b then a else e
  have hv : v∣n := by
    cases b
    · exact he'
    · exact ha
  have hvmod : v%19=(if b then a%19 else e%19) := by cases b <;> rfl
  have eq : scale i*c+scale j*v ≡ scale i*(c%19)+scale j*(v%19) [MOD 19] :=
    (Nat.ModEq.mul_left (scale i) (Nat.mod_modEq c 19).symm).add
      (Nat.ModEq.mul_left (scale j) (Nat.mod_modEq v 19).symm)
  apply fail
  refine ⟨scale i*c,scale j*v,Nat.mul_dvd_mul (scale_dvd i) hc,
    Nat.mul_dvd_mul (scale_dvd j) hv,Or.inl (Nat.dvd_of_mod_eq_zero ?_)⟩
  exact Eq.trans eq (by simpa only [hvmod] using h)

private theorem scaled_split {u n : ℕ} (hu : u∣4*n) :
    ∃ s∈([1,2,4] : List ℕ), ∃ d : ℕ, d∣n ∧ u=s*d := by
  have hu' : u∣2*(2*n) := by simpa only [←Nat.mul_assoc] using hu
  obtain ⟨s,hs,e,he,hue⟩ := split_two hu'
  obtain ⟨t,ht,d,hd,hed⟩ := split_two he
  have prods : ∀ s∈([1,2] : List ℕ), ∀ t∈([1,2] : List ℕ),
      s*t∈([1,2,4] : List ℕ) := by decide +kernel
  exact ⟨s*t,prods s hs t ht,d,hd,by rw [hue,hed,Nat.mul_assoc]⟩

private theorem safe :
    ∀ r∈([1,2,7,8,10,11,12] : List ℕ), ∀ b : Bool,
    ∀ a∈palette r b, ∀ e∈palette r b, ∀ s∈([1,2,4] : List ℕ),
    ∀ t∈([1,2,4] : List ℕ),
    (s*a+t*e)%19≠0 ∧ (s*a+r*(t*e))%19≠0 := by decide +kernel

/-- The failure of the literal unweighted or weighted divisor-pair test is
equivalent to containment in one of the eight explicit maximal residue sets. -/
theorem fails_iff_palette {p n : ℕ} (hp : p%19=n%19)
    (hr : p%19∈([1,2,7,8,10,11,12] : List ℕ)) :
    ¬hit p n ↔ ∃ b : Bool, ∀ d : ℕ, d∣n → d%19∈palette (p%19) b := by
  constructor
  · intro fail
    have all := all_rows hp hr fail
    by_cases hr1 : p%19=1
    · by_cases hc : ∀ d : ℕ, d∣n → d%19∈([1,7,11] : List ℕ)
      · exact ⟨true,by simpa [hr1,palette] using hc⟩
      · push_neg at hc
        obtain ⟨a,ha,hnc⟩ := hc
        have fine : ∀ x : Fin 19, possible 1 x.val=true →
            x.val∉([1,7,11] : List ℕ) → x.val∈([2,4,5,8,10,12] : List ℕ) := by decide +kernel
        have hx := fine ⟨a%19,Nat.mod_lt _ (by decide)⟩ (hr1 ▸ all a ha) hnc
        refine ⟨false,?_⟩
        intro d hd
        have no := separate (hp.symm.trans hr1) fail ha hd hx
        have tab : ∀ x : Fin 19, possible 1 x.val=true →
            x.val∉([7,11] : List ℕ) → x.val∈palette 1 false := by decide +kernel
        rw [hr1]
        exact tab ⟨d%19,Nat.mod_lt _ (by decide)⟩ (hr1 ▸ all d hd) no
    · have tab : ∀ r a : Fin 19, r.val≠1 → possible r.val a.val=true →
          a.val∈palette r.val false := by decide +kernel
      exact ⟨false,fun d hd => tab ⟨p%19,Nat.mod_lt _ (by decide)⟩
        ⟨d%19,Nat.mod_lt _ (by decide)⟩ hr1 (all d hd)⟩
  · rintro ⟨b,pal⟩ ⟨u,v,hu,hv,hit⟩
    obtain ⟨s,hs,d,hd,rfl⟩ := scaled_split hu
    obtain ⟨t,ht,e,he,rfl⟩ := scaled_split hv
    obtain ⟨h0,hp0⟩ := safe (p%19) hr b _ (pal _ hd) _ (pal _ he) _ hs _ ht
    have du := Nat.ModEq.mul_left s (Nat.mod_modEq d 19).symm
    have ev := Nat.ModEq.mul_left t (Nat.mod_modEq e 19).symm
    rcases hit with end1 | end2
    · exact h0 (Eq.trans (Eq.symm (du.add ev)) (Nat.mod_eq_zero_of_dvd end1))
    · have eq := du.add ((Nat.mod_modEq p 19).symm.mul ev)
      exact hp0 (Eq.trans (Eq.symm eq) (Nat.mod_eq_zero_of_dvd end2))

end Sierpinski.FixedCubic
