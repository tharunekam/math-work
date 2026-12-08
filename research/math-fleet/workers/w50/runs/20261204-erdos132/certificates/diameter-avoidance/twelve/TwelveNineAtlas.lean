import TwelveNinePhysicalFrequency
import TwelveMeasured

noncomputable section
namespace Erdos132.TwelveNineAtlas
open Finset Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord
open Erdos132.FieldSpoke (Model RadiusGroup)
open Erdos132.FieldSpoke.PlaneFrame (physicalWord)
open Erdos132.FourCoefficient (constant eval)
open Erdos132.TwelveNineRootLinks
open Erdos132.TwelveNinePhysicalFrequency (table)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

def matches (m : Model) (g : RadiusGroup) (q : Chart) : Bool :=
  decide (q.code=m.word ∧ g.words=q.arms ∧ m.palette=q.old.map constant ∧
    g.denominator=constant g.denominator.a ∧ g.denominator.a≠0 ∧
    g.numerator=constant (q.fresh*g.denominator.a) ∧
    ∀ i j : Fin 9,Erdos132.FieldSpoke.edge m i.val j.val=constant (core q i.val j.val))

def allGroups (m : Model) : Bool := m.groups.all fun g=>charts.any fun q=>matches m g q

def checkTriple (q : Chart) (u v w : ℕ) : Bool :=
  decide (u=v ∨ u=w ∨ v=w ∨ gram q*q.fresh<link q u v ∨
    gram q*q.fresh<link q u w ∨ gram q*q.fresh<link q v w) ||
    (List.range 4).any (fun k=>decide ((table q ![u,v,w] k).card/2<13))

def quotas (q : Chart) : Bool := decide (0<gram q) &&
  (q.arms.all fun u=>q.arms.all fun v=>q.arms.all fun w=>checkTriple q u v w)

theorem verified : charts.all quotas=true := by decide +kernel

private theorem mapDefault {α β : Type*} (f : α→β) (d : α) (xs : List α) (i : ℕ) :
    (xs.map f).getD i (f d)=f (xs.getD i d) := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons v vs ih => cases i with
    | zero => rfl
    | succ j => exact ih j

/-- Once the normalized table and common fifth radius are fixed, every spoke
of every outside point is an actual squared Euclidean distance in that chart. -/
theorem decoded {m : Model} {q : Chart} {t D : ℝ} (palette : m.palette=q.old.map constant)
    (fresh : D=(q.fresh:ℝ)) (u i : ℕ) :
    measuredSpoke m t D u i=(spoke q u i:ℝ) := by
  have values : m.palette.map (fun v=>eval v t)=q.old.map (fun n=>(n:ℝ)) := by
    rw [palette,List.map_map]
    simp [Function.comp_def,eval,constant]
  unfold measuredSpoke spoke
  rw [values,fresh]
  simpa only [List.map_append,List.map_cons,List.map_nil,Int.cast_zero,Erdos132.FieldQuota.digit] using
    mapDefault (fun n : ℤ=>(n:ℝ)) 0 (q.old++[q.fresh]) ((u/8^i)%8)

/-- The original finite radius-group certificate and the independent integer
pair table exclude a real twelve-site counterexample. Only the physical
diameter upper bound and the four twelve-site popularity lower bounds enter. -/
theorem exclude {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ} {m : Model}
    {r : Erdos132.FieldQuota.Root} (ctx : Erdos132.TwelvePhysical.Context A 9 x R)
    (hm : m.n=9) (plen : m.palette.length=4) (reg : Registered m r)
    (norm : Erdos132.FieldReparam.Gram.NormalizedCore m x (fun k=>(R k.val)^2))
    (full : allGroups m=true) : False := by
  classical
  have cm : Erdos132.TwelvePhysical.Context A m.n x R := by simpa only [hm] using ctx
  obtain ⟨s,t,sp,ch,ex,inj,rec,scales⟩ := Erdos132.TwelvePhysical.measured cm reg (by omega) plen norm
  let O := A\physicalCore 9 x
  let f := physicalWord m s t x
  have size : O.card=3 := by
    dsimp only [O]
    rw [card_sdiff_of_subset ctx.inSet,ctx.size,Erdos132.TwelvePhysical.core_card ctx]
  let e : Fin 3 ≃ ↥O := (Finset.equivFinOfCardEq size).symm
  let out (i : Fin 3) : Plane := (e i).val
  let w (i : Fin 3) := f (out i)
  have inside (i : Fin 3) : out i∈A\physicalCore m.n x := by
    simpa only [hm] using (e i).property
  obtain ⟨g,hg,_,gval⟩ := rec (out 0) (inside 0)
  have coverQ := List.all_eq_true.mp full g hg
  obtain ⟨q,listed,signed⟩ := List.any_eq_true.mp coverQ
  obtain ⟨_,arms,pal,den,denNZ,num,enc⟩ := of_decide_eq_true
    (show decide (q.code=m.word ∧ g.words=q.arms ∧ m.palette=q.old.map constant ∧
      g.denominator=constant g.denominator.a ∧ g.denominator.a≠0 ∧
      g.numerator=constant (q.fresh*g.denominator.a) ∧
      ∀ i j : Fin 9,Erdos132.FieldSpoke.edge m i.val j.val=constant (core q i.val j.val))=true from signed)
  have vv := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified q listed)
  have gramPos : 0<(gram q:ℝ) := by exact_mod_cast (of_decide_eq_true vv.1 : (0:ℤ)<gram q)
  obtain ⟨_,_,_,_,_,special,cover,bind⟩ := reg
  have coeffs := Erdos132.FieldSpoke.AnchorCover.coefficients cover
  have sep : Erdos132.FieldSpoke.separated m m.groups=true := by
    have h := ch.checked
    unfold Erdos132.FieldSpoke.Model.check at h
    simp only [Bool.and_eq_true] at h
    tauto
  have allowed (i : Fin 3) : w i∈q.arms := by
    obtain ⟨h,hh,hw,hval⟩ := rec (out i) (inside i)
    have same := Erdos132.FieldSpoke.same_group_of_measured_radius ch.root ch.irreducible sep hh hg
      (coeffs.2 h hh) (coeffs.2 g hg) hval gval
    subst h
    simpa only [←arms] using hw
  have evDen : eval g.denominator t=(g.denominator.a:ℝ) := by
    calc eval g.denominator t=eval (constant g.denominator.a) t := congrArg (fun a=>eval a t) den
         _=_ := by simp [eval,constant]
  have evNum : eval g.numerator t=(q.fresh:ℝ)*(g.denominator.a:ℝ) := by
    rw [num]
    simp [eval,constant]
  have nz : (g.denominator.a:ℝ)≠0 := by exact_mod_cast denNZ
  rw [evNum,evDen] at gval
  have fresh : (R 4)^2/s=(q.fresh:ℝ) := (mul_right_cancel₀ nz gval).symm
  have dCap : (R 4)^2=s*(q.fresh:ℝ) := by
    simpa only [mul_comm] using (div_eq_iff sp.ne').mp fresh
  have old (i j : Fin 9) : sqDist (x i.val) (x j.val)=s*(core q i.val j.val:ℝ) := by
    have h := (ch.realizes i.val (by simpa only [hm] using i.isLt) j.val (by simpa only [hm] using j.isLt)).2
    rw [enc i j] at h
    have eq : sqDist (x i.val) (x j.val)/s=(core q i.val j.val:ℝ) := by
      simpa [Erdos132.FieldSpoke.PlaneFrame.length,constant,eval] using h.symm
    simpa only [mul_comm] using (div_eq_iff sp.ne').mp eq
  have rows (i : Fin 3) (j : Fin 9) : sqDist (out i) (x j.val)=s*(spoke q (w i) j.val:ℝ) := by
    have h := spoke_at_site sp plen (ex (out i) (inside i)) (by simpa only [hm] using j.isLt)
    simpa only [decoded pal fresh] using h
  have three (i : Fin 3) (j : Fin 3) :
      sqDist (out i) (![x 0,x 1,x 2] j)=s*(spoke q (w i) j.val:ℝ) := by
    fin_cases j <;> exact rows i _
  have peers (i j : Fin 3) : (gram q:ℝ)*sqDist (out i) (out j)=s*(link q (w i) (w j):ℝ) :=
    Erdos132.TwelveNineLinkGeometry.scaled_link q _ _ _ _ _ _ _ sp (old 0 1) (old 0 2) (old 1 2) (three i) (three j)
  have injected : Function.Injective w := by
    intro i j h
    exact e.injective (Subtype.ext (inj (inside i) (inside j) h))
  have linkCap (i j : Fin 3) (ne : i≠j) : link q (w i) (w j)≤gram q*q.fresh := by
    have diff : out i≠out j := fun eq=>ne (e.injective (Subtype.ext eq))
    obtain ⟨k,hk,len⟩ := ctx.measured (out i) (Finset.mem_sdiff.mp (inside i)).1
      (out j) (Finset.mem_sdiff.mp (inside j)).1 diff
    have cap : sqDist (out i) (out j)≤s*(q.fresh:ℝ) := by
      rw [←dCap]
      simp only [sqDist,len]
      rcases lt_or_eq_of_le hk with small|rfl
      · exact pow_le_pow_left₀ (ctx.nonneg k hk) (ctx.top k small).le 2
      · exact le_rfl
    have mul := mul_le_mul_of_nonneg_left cap gramPos.le
    rw [peers i j] at mul
    have realLe : (link q (w i) (w j):ℝ)≤((gram q*q.fresh:ℤ):ℝ) := by
      apply (mul_le_mul_left₀ sp).mp
      rw [Int.cast_mul]
      calc s*(link q (w i) (w j):ℝ) ≤ (gram q:ℝ)*(s*(q.fresh:ℝ)) := mul
           _ = _ := by ring
    exact_mod_cast realLe
  have checked := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp vv.2 (w 0) (allowed 0))
    (w 1) (allowed 1)) (w 2) (allowed 2)
  have n01 : w 0≠w 1 := injected.ne (by decide)
  have n02 : w 0≠w 2 := injected.ne (by decide)
  have n12 : w 1≠w 2 := injected.ne (by decide)
  have p01 := not_lt_of_ge (linkCap 0 1 (by decide))
  have p02 := not_lt_of_ge (linkCap 0 2 (by decide))
  have p12 := not_lt_of_ge (linkCap 1 2 (by decide))
  unfold checkTriple at checked
  simp only [n01,n02,n12,p01,p02,p12,or_self,decide_false,Bool.false_or] at checked
  obtain ⟨k,hk,small⟩ := List.any_eq_true.mp checked
  have kn := List.mem_range.mp hk
  let hue : Fin 4 := ⟨k,kn⟩
  have v := scales hue
  rw [pal] at v
  have coeff : (q.old.map constant).getD k Erdos132.FieldSpoke.zero=constant (q.old.getD k 0) :=
    mapDefault constant 0 q.old k
  change (R k)^2=s*eval ((q.old.map constant).getD k Erdos132.FieldSpoke.zero) t at v
  rw [coeff] at v
  have val : (R k)^2=s*(q.old.getD k 0:ℝ) := by simpa [constant,eval] using v
  have onto := Erdos132.TwelveNinePhysicalFrequency.cover (A:=A) (x:=x) (p:=out) (by
    intro z hz
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
    exact ⟨i,congrArg Subtype.val hi⟩)
  have bound := Erdos132.TwelveNinePhysicalFrequency.upper sp k val onto
    (Erdos132.TwelveNinePhysicalFrequency.measure old rows peers)
  have eta : ![w 0,w 1,w 2]=w := by funext i; fin_cases i <;> rfl
  have low := (of_decide_eq_true small : (table q ![w 0,w 1,w 2] k).card/2<13)
  rw [eta] at low
  exact (not_lt_of_ge (ctx.popular k kn)) (bound.trans_lt low)

end Erdos132.TwelveNineAtlas
#print axioms Erdos132.TwelveNineAtlas.verified
#print axioms Erdos132.TwelveNineAtlas.exclude
