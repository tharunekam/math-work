import ResidualWidthTransfer
import ResidualFactorCheck
import ResidualMeasuredCarrier

namespace Erdos132.ResidualCarrierIdentities

open Erdos132.ResidualScreen (Geometry)
open Erdos132.TenResidualExtensions (Carrier)
open Erdos132.ResidualSpecialization (asPolynomial reduce_zero)

abbrev atom (m : ExactModel) (i : ℕ) := m.equations.getD i []

def dataCheck (m : ExactModel) (c : Carrier) (g : Geometry) (z : ZMod g.p) : Bool :=
  decide (c.sites≥10 ∧ g.values.size>0 ∧ g.values.size≤8 ∧
    m.equations.size=g.values.size ∧ g.values.toList.Nodup) &&
  (atom m 0).all (fun a=>a==0) &&
  (List.range g.values.size).all (fun i=>decide ((g.val i)<g.p ∧ atRoot z (atom m i)=(g.val i:ZMod g.p)) &&
    (List.range c.sites).any (fun a=>(List.range c.sites).any (fun b=>c.hue a b==i))) &&
  (List.range c.sites).all (fun i=>(List.range c.sites).all (fun j=>
    decide (c.hue i j<g.values.size ∧ c.hue i j=c.hue j i ∧ (c.hue i j=0 ↔ i=j)))) &&
  (List.range m.extra.size).all (fun j=>
    let s:=(m.extra.getD j ((0,0,0),#[])).1
    decide (atRoot z (frame m c s).area ≠ 0))

def coreNames (c : Carrier) (g : Geometry) : Bool :=
  (List.range 10).all (fun i=>(List.range 10).all (fun j=>
    decide (i≠j → c.hue i j∈g.old))) &&
  g.old.all (fun x=>(List.range 10).any (fun i=>(List.range 10).any
    (fun j=>decide (i<j ∧ c.hue i j=x))))

theorem old_name (c : Carrier) (g : Geometry) (names : coreNames c g=true)
    {i j : ℕ} (hi : i<10) (hj : j<10) (ne : i≠j) : c.hue i j∈g.old := by
  have z := (Bool.and_eq_true.mp names).1
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp z i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)) ne

theorem old_edge (c : Carrier) (g : Geometry) (names : coreNames c g=true)
    {h : ℕ} (hh : h∈g.old) : ∃ i<10,∃ j<10,i<j ∧ c.hue i j=h := by
  have z := List.all_eq_true.mp (Bool.and_eq_true.mp names).2 h hh
  simpa only [List.any_eq_true,List.mem_range,decide_eq_true_eq] using z

theorem physical_horner (β : ℝ) (v : Vec) :
    (Polynomial.eval₂RingHom (algebraMap ℚ ℝ) β)
      ((asPolynomial v).map (algebraMap ℤ ℚ))=atRoot β v := by
  let E:=Polynomial.eval₂RingHom (algebraMap ℚ ℝ) β
  change E ((asPolynomial v).map (algebraMap ℤ ℚ))=_
  induction v with
  | nil => simp [asPolynomial,atRoot]
  | cons n l ih =>
    simp only [asPolynomial,atRoot,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_X,map_add,map_mul,ih]
    simp [E]

theorem as_monic (s : List ℤ) : asPolynomial (s++[1])=Erdos132.ResidualFactors.polynomial s := by
  induction s with
  | nil => simp [asPolynomial,Erdos132.ResidualFactors.polynomial]
  | cons a t ih => simp [asPolynomial,Erdos132.ResidualFactors.polynomial,ih]

theorem specialized {p : ℕ} (β : ℝ) (z : ZMod p) (s : List ℤ)
    (irred : Irreducible ((Erdos132.ResidualFactors.polynomial s).map (algebraMap ℤ ℚ)))
    (realRoot : atRoot β (s++[1])=0) (splitRoot : atRoot z (s++[1])=0)
    (v : Vec) (real : atRoot β v=0) : atRoot z v=0 := by
  let E:=Polynomial.eval₂RingHom (algebraMap ℚ ℝ) β
  let F:=Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) z
  have rv (a : Vec) : E ((asPolynomial a).map (algebraMap ℤ ℚ))=atRoot β a :=
    physical_horner β a
  have fv (a : Vec) : F (asPolynomial a)=atRoot z a := Erdos132.ResidualSpecialization.cast_values z a
  have re := (rv (s++[1])).trans realRoot
  have fe := (fv (s++[1])).trans splitRoot
  rw [as_monic] at re fe
  rw [←fv]
  exact reduce_zero _ (Erdos132.ResidualFactors.monic_word s) irred E F re fe _ ((rv v).trans real)

theorem shape_checked (m : ExactModel) (c : Carrier) (g : Geometry) (z : ZMod g.p)
    (ok : dataCheck m c g z=true) :
    c.sites≥10 ∧ g.values.size>0 ∧ g.values.size≤8 ∧
    m.equations.size=g.values.size ∧ g.values.toList.Nodup := by
  unfold dataCheck at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  tauto

theorem table_checked (m : ExactModel) (c : Carrier) (g : Geometry) (z : ZMod g.p)
    (ok : dataCheck m c g z=true) (i j : ℕ) (hi : i<c.sites) (hj : j<c.sites) :
    c.hue i j<g.values.size ∧ c.hue i j=c.hue j i ∧ (c.hue i j=0 ↔ i=j) := by
  have t : (List.range c.sites).all (fun i=>(List.range c.sites).all (fun j=>
    decide (c.hue i j<g.values.size ∧ c.hue i j=c.hue j i ∧ (c.hue i j=0 ↔ i=j))))=true := by
    unfold dataCheck at ok
    simp only [Bool.and_eq_true] at ok
    tauto
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp t i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))

theorem atom_checked (m : ExactModel) (c : Carrier) (g : Geometry) (z : ZMod g.p)
    (ok : dataCheck m c g z=true) {i : ℕ} (hi : i<g.values.size) :
    g.val i<g.p ∧ atRoot z (atom m i)=(g.val i:ZMod g.p) ∧
    ∃ a<c.sites,∃ b<c.sites,c.hue a b=i := by
  have t : (List.range g.values.size).all (fun i=>decide ((g.val i)<g.p ∧ atRoot z (atom m i)=(g.val i:ZMod g.p)) &&
    (List.range c.sites).any (fun a=>(List.range c.sites).any (fun b=>c.hue a b==i)))=true := by
    unfold dataCheck at ok
    simp only [Bool.and_eq_true] at ok
    tauto
  have h:=List.all_eq_true.mp t i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem distinct_atoms (m : ExactModel) (c : Carrier) (g : Geometry) [NeZero g.p] (z : ZMod g.p)
    (β : ℝ) (ok : dataCheck m c g z=true)
    (descend : ∀ v : Vec,atRoot β v=0 → atRoot z v=0)
    {i j : ℕ} (hi : i<g.values.size) (hj : j<g.values.size)
    (same : atRoot β (atom m i)=atRoot β (atom m j)) : i=j := by
  have real : atRoot β (sub (atom m i) (atom m j))=0 := by simpa [at_sub] using same
  have finite := descend _ real
  have a:=atom_checked m c g z ok hi
  have b:=atom_checked m c g z ok hj
  rw [at_sub,a.2.1,b.2.1,sub_eq_zero] at finite
  have zv:=congrArg ZMod.val finite
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt a.1,Nat.mod_eq_of_lt b.1] at zv
  have nodup: g.values.toList.Nodup := (shape_checked m c g z ok).2.2.2.2
  have i' : i<g.values.toList.length := by simpa using hi
  have j' : j<g.values.toList.length := by simpa using hj
  have raw : g.values.toList.get ⟨i,i'⟩=g.values.toList.get ⟨j,j'⟩ := by
    simpa [Geometry.val,Array.getD,hi,hj] using zv
  exact congrArg Fin.val (nodup.get_inj_iff.mp raw)

theorem area_nonzero (m : ExactModel) (c : Carrier) (g : Geometry) (z : ZMod g.p)
    (β : ℝ) (ok : dataCheck m c g z=true) (size : m.extra.size=c.sites-10)
    (descend : ∀ v : Vec,atRoot β v=0 → atRoot z v=0)
    {e : ℕ} (he : e<c.sites) (low : 10≤e) : (realRows β m c e).h≠0 := by
  have t : (List.range m.extra.size).all (fun j=>
    let s:=(m.extra.getD j ((0,0,0),#[])).1
    decide (atRoot z (frame m c s).area ≠ 0))=true := by
    unfold dataCheck at ok
    simp only [Bool.and_eq_true] at ok
    tauto
  have q := of_decide_eq_true (List.all_eq_true.mp t (e-10) (List.mem_range.mpr (by omega)))
  exact fun zero=>q (descend _ zero)

#print axioms specialized
#print axioms atom_checked
#print axioms distinct_atoms
#print axioms area_nonzero

end Erdos132.ResidualCarrierIdentities
