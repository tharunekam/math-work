import ResidualCarrierRealization
import SyntheticCarrierGeometry

namespace Erdos132.ResidualCarrierIdentities

open Erdos132.ResidualScreen (Geometry)
open Erdos132.TenResidualExtensions (Carrier)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.SyntheticCarriers (Row complete exact_matrix)

def realRows (x : ℝ) (m : ExactModel) (c : Carrier) (e : ℕ) : Row :=
  let s:=(m.extra.getD (e-10) ((0,0,0),#[])).1
  let v:=weights m c s e
  ⟨s.1,s.2.1,s.2.2,atRoot x v.denom,atRoot x v.fst,atRoot x v.snd⟩

abbrev realMatrix (x : ℝ) (m : ExactModel) (c : Carrier) (i j : ℕ) : ℝ :=
  atRoot x (value m c i j)

private theorem prerequisites (m : ExactModel) (c : Carrier) (g : Geometry)
    (ok : checked m c g=true) {i : ℕ} (hi : i<m.extra.size) :
    let s:=(m.extra.getD i ((0,0,0),#[])).1
    s.1<s.2.1 ∧ s.2.1<s.2.2 ∧ s.2.2<10 := by
  have tests : (List.range m.extra.size).all (testExtra m c)=true := by
    unfold checked at ok
    simp only [Bool.and_eq_true] at ok
    tauto
  have test:=List.all_eq_true.mp tests i (List.mem_range.mpr hi)
  let s:=(m.extra.getD i ((0,0,0),#[])).1
  let qs:=(m.extra.getD i ((0,0,0),#[])).2
  have lim : s.1<s.2.1 ∧ s.2.1<s.2.2 ∧ s.2.2<10 ∧ qs.size=c.sites :=
    of_decide_eq_true (Bool.and_eq_true.mp test).1
  exact ⟨lim.1,lim.2.1,lim.2.2.1⟩

theorem actual_measurements (x : ℝ) (m : ExactModel) (c : Carrier) (g : Geometry)
    (ok : checked m c g=true) (root : atRoot x m.relation=0)
    (P : ℕ→Plane) (L : ℝ) (ten : 10≤c.sites)
    (symm : ∀ i<c.sites,∀ j<c.sites, c.hue i j=c.hue j i)
    (old : ∀ i<10,∀ j<10,realMatrix x m c i j=L*sqDist (P i) (P j))
    (area : ∀ e<c.sites,10≤e → (realRows x m c e).h≠0) :
    ∀ e<c.sites,∀ w<c.sites,realMatrix x m c e w=
      L*sqDist (complete P (realRows x m c) e) (complete P (realRows x m c) w) := by
  have size : m.extra.size=c.sites-10 := by
    unfold checked at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    tauto
  have sym (i : ℕ) (hi : i<c.sites) (j : ℕ) (hj : j<c.sites) :
      realMatrix x m c i j=realMatrix x m c j i := by
    simp only [realMatrix,value,symm i hi j hj]
  apply exact_matrix c.sites ten P (realRows x m c) (realMatrix x m c) L sym old
  · intro e he bound
    have ini : e-10<m.extra.size := by omega
    have ⟨ij,jk,kt⟩:=prerequisites m c g ok ini
    refine ⟨?_,?_,kt,area e he bound⟩
    · exact lt_trans ij (lt_trans jk kt)
    · exact lt_trans jk kt
  · intro e he bound w hw
    have ini : e-10<m.extra.size := by omega
    let s:=(m.extra.getD (e-10) ((0,0,0),#[])).1
    let v:=weights m c s e
    have ⟨ij,jk,kt⟩:=prerequisites m c g ok ini
    have ai : s.1<c.sites := by change s.1<s.2.1 at ij; change s.2.1<s.2.2 at jk; omega
    have bi : s.2.1<c.sites := by change s.2.1<s.2.2 at jk; omega
    have ci : s.2.2<c.sites := by omega
    have h:=extra_equation x m c g ok root ini hw
    have rewrite_index : 10+(e-10)=e := by omega
    rw [rewrite_index] at h
    have main : atRoot x v.denom*atRoot x v.denom*realMatrix x m c e w -
      atRoot x v.denom*(atRoot x v.third*realMatrix x m c w s.1+
        atRoot x v.fst*realMatrix x m c w s.2.1+atRoot x v.snd*realMatrix x m c w s.2.2)+
      atRoot x v.spread=0 := by
      simpa only [residual,s,v,realMatrix,at_add,at_sub,at_mul] using h
    have z : atRoot x v.third=atRoot x v.denom-atRoot x v.fst-atRoot x v.snd := by
      simp [v,weights]
    have spread : atRoot x v.spread=
      atRoot x v.third*atRoot x v.fst*realMatrix x m c s.1 s.2.1+
      atRoot x v.third*atRoot x v.snd*realMatrix x m c s.1 s.2.2+
      atRoot x v.fst*atRoot x v.snd*realMatrix x m c s.2.1 s.2.2 := by
      simp [v,weights,frame,realMatrix]
    rw [sym w hw s.1 ai,sym w hw s.2.1 bi,sym w hw s.2.2 ci,spread,z] at main
    change atRoot x v.denom^2*realMatrix x m c e w =
      atRoot x v.denom*((atRoot x v.denom-atRoot x v.fst-atRoot x v.snd)*realMatrix x m c s.1 w+
        atRoot x v.fst*realMatrix x m c s.2.1 w+atRoot x v.snd*realMatrix x m c s.2.2 w) -
        ((atRoot x v.denom-atRoot x v.fst-atRoot x v.snd)*atRoot x v.fst*realMatrix x m c s.1 s.2.1+
         (atRoot x v.denom-atRoot x v.fst-atRoot x v.snd)*atRoot x v.snd*realMatrix x m c s.1 s.2.2+
         atRoot x v.fst*atRoot x v.snd*realMatrix x m c s.2.1 s.2.2)
    linear_combination main

#print axioms actual_measurements

end Erdos132.ResidualCarrierIdentities
