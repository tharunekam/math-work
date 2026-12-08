import SharpRows
import MixedCubicDivisor
import Mathlib.Data.Nat.Factors

/-! Structural upper and lower inclusions for the actual single fixed
denominator x=4n, p≡n mod 19. -/
namespace Sierpinski.FixedCubic
open OffsetNineteen

def cubics : List ℕ := [1,7,11]
def scaled : List ℕ := [1,2,3,4,6,7,9,11,14]
def allCubic (n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q∣n → q%19∈cubics
def hit (p n : ℕ) : Prop :=
  ∃ u v : ℕ, u∣4*n ∧ v∣4*n ∧ (19∣u+v ∨ 19∣u+p*v)

private theorem cubic_closed :
    ∀ a∈cubics, ∀ b∈cubics, (a*b)%19∈cubics := by decide +kernel

private theorem cubic_prod (L : List ℕ) (h : ∀ a∈L, a%19∈cubics) :
    L.prod%19∈cubics := by
  induction L with
  | nil => decide
  | cons a T ih =>
    rw [List.prod_cons,Nat.mul_mod]
    exact cubic_closed _ (h a (List.mem_cons_self ..)) _
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

private theorem cubic_divisor {n d : ℕ} (hn : 0<n) (hall : allCubic n) (hd : d∣n) :
    d%19∈cubics := by
  have hpos := Nat.pos_of_dvd_of_pos hd hn
  have vals := cubic_prod d.primeFactorsList (fun a ha =>
    hall a (Nat.prime_of_mem_primeFactorsList ha) ((Nat.dvd_of_mem_primeFactorsList ha).trans hd))
  simpa only [Nat.prod_primeFactorsList hpos.ne'] using vals

private theorem split_two {d n : ℕ} (hd : d∣2*n) :
    ∃ s∈([1,2] : List ℕ), ∃ e : ℕ, e∣n ∧ d=s*e := by
  by_cases hh : 2∣d
  · obtain ⟨e,rfl⟩ := hh
    exact ⟨2,by decide,e,Nat.dvd_of_mul_dvd_mul_left (by decide) hd,rfl⟩
  · exact ⟨1,by decide,d,(Nat.prime_two.coprime_iff_not_dvd.mpr hh).symm.dvd_of_dvd_mul_left hd,
      (Nat.one_mul _).symm⟩

private theorem scaled_divisor {d n : ℕ} (hn : 0<n) (hall : allCubic n) (hd : d∣4*n) :
    d%19∈scaled := by
  have h4 : d∣2*(2*n) := by simpa only [←Nat.mul_assoc] using hd
  obtain ⟨s,hs,e,he,hde⟩ := split_two h4
  obtain ⟨t,ht,f,hf,hef⟩ := split_two he
  have tab : ∀ s∈([1,2] : List ℕ), ∀ t∈([1,2] : List ℕ), ∀ r∈cubics,
      ((s*t)*r)%19∈scaled := by decide +kernel
  have expr : d=(s*t)*f := by rw [hde,hef,Nat.mul_assoc]
  have eq : ((s*t)*f)%19=((s*t)*(f%19))%19 :=
    Nat.ModEq.mul_left (s*t) (Nat.mod_modEq f 19).symm
  rw [expr,eq]
  exact tab _ hs _ ht _ (cubic_divisor hn hall hf)

/-- The cubic semigroup contributes only genuine exceptions to x=4n. -/
theorem cubic_fails {p n : ℕ} (hn : 0<n) (hp : p%19=n%19) (hall : allCubic n) :
    ¬hit p n := by
  rintro ⟨u,v,hu,hv,hh⟩
  have tab : ∀ r∈cubics, ∀ a∈scaled, ∀ b∈scaled,
      (a+b)%19≠0 ∧ (a+r*b)%19≠0 := by decide +kernel
  have hp' : p%19∈cubics := hp.symm ▸ cubic_divisor hn hall (Nat.dvd_refl n)
  obtain ⟨h1,h2⟩ := tab _ hp' _ (scaled_divisor hn hall hu) _ (scaled_divisor hn hall hv)
  rcases hh with hh | hh
  · exact h1 ((Nat.add_mod u v 19).symm.trans (Nat.mod_eq_zero_of_dvd hh))
  · have eq : u+p*v ≡ u%19+(p%19)*(v%19) [MOD 19] :=
      (Nat.mod_modEq u 19).symm.add ((Nat.mod_modEq p 19).symm.mul (Nat.mod_modEq v 19).symm)
    exact h2 (Eq.trans (Eq.symm eq) (Nat.mod_eq_zero_of_dvd hh))

private theorem all_rows {p n : ℕ} (hp : p%19=n%19)
    (hr : p%19∈([1,2,7,8,10,11,12] : List ℕ)) (fail : ¬hit p n) :
    ∀ d : ℕ, d∣n → possible (p%19) (d%19)=true := by
  intro d hd
  obtain ⟨e,rfl⟩ := hd
  by_contra h
  have failbit : possible (p%19) (d%19)=false := by simpa using h
  have ecast : (d : ZMod 19)*(e : ZMod 19)=(p : ZMod 19) := by
    rw [←Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hp.symm
  obtain ⟨i,j,hij⟩ := checked_rows (p : ZMod 19) d e ecast
    (by simpa only [ZMod.val_natCast] using hr)
    (by simpa only [ZMod.val_natCast] using failbit)
  apply fail
  refine ⟨entry d e i,entry d e j,entry_dvd _ _ _,entry_dvd _ _ _,?_⟩
  rcases hij with h | h
  · left
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add,cast_entry] using h
  · right
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add,Nat.cast_mul,cast_entry] using h

/-- All other fixed-offset exceptions have at most six prime factors, with
multiplicity, outside the residue class 1. -/
theorem pure_or_six {p n : ℕ} (hn : 0<n) (hp : p%19=n%19)
    (hr : p%19∈([1,2,7,8,10,11,12] : List ℕ)) (fail : ¬hit p n) :
    allCubic n ∨ (n.primeFactorsList.filter (fun q => q%19 != 1)).length≤6 := by
  classical
  by_cases h : allCubic n
  · exact Or.inl h
  right
  unfold allCubic at h
  push_neg at h
  obtain ⟨a,ha,han,hnc⟩ := h
  have hnc' : a%19≠1 ∧ a%19≠7 ∧ a%19≠11 := by simpa [cubics] using hnc
  let L := n.primeFactorsList.filter (fun q => q%19 != 1)
  have hprod : L.prod ∣ n := by
    rw [←Nat.prod_primeFactorsList hn.ne']
    exact List.Sublist.prod_dvd_prod List.filter_sublist
  have hnon : ∀ q∈L, ¬SharpRows.cubic (q%19) := by
    intro q hq hcube
    obtain ⟨hmem,hnot⟩ := List.mem_filter.mp hq
    have hnot1 : q%19≠1 := by simpa using hnot
    have hc : q%19=7 ∨ q%19=11 := hcube.resolve_left hnot1
    have neq : q≠a := by rintro rfl; rcases hc with h | h <;> omega
    have cop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactorsList hmem) ha).mpr neq
    have hqa := cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactorsList hmem) han
    obtain ⟨u,v,hu,hv,h19⟩ := MixedCubic.mixed_opposite q a hc hnc'
    have h4 := Nat.mul_dvd_mul_left 4 hqa
    exact fail ⟨u,v,hu.trans h4,hv.trans h4,Or.inl h19⟩
  have bound := SharpRows.sharp_non_cubic_bound hr (all_rows hp hr fail) L hprod hnon
  have limits : ∀ r∈([1,2,7,8,10,11,12] : List ℕ), SharpRows.limit r≤6 := by decide +kernel
  exact bound.trans (limits _ hr)

end Sierpinski.FixedCubic
