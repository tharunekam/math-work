import TwelveMeasured
import TwelveEightObstruction
import ElevenEightAtlas

noncomputable section
namespace Erdos132.TwelveEightAtlas
open Finset Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldTables Erdos132.FieldSpoke (Model RadiusGroup)
open Erdos132.FieldSpoke.PlaneFrame (physicalWord)
open Erdos132.FourCoefficient (constant eval)
open Erdos132.ElevenEightRootLinks Erdos132.ElevenEightAtlas (matches allGroups decoded)
open Erdos132.TwelvePhysical (Context)
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

theorem exclude {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ} {m : Model}
    {r : Erdos132.FieldQuota.Root} (ctx : Context A 8 x R)
    (hm : m.n=8) (plen : m.palette.length=4) (reg : Registered m r)
    (norm : Erdos132.FieldReparam.Gram.NormalizedCore m x (fun k=>(R k.val)^2))
    (full : allGroups m=true) : False := by
  classical
  have cm : Context A m.n x R := by simpa only [hm] using ctx
  obtain ⟨s,t,sp,ch,ex,inj,rec,scales⟩ := Erdos132.TwelvePhysical.measured cm reg (by omega) plen norm
  let O := A\physicalCore 8 x
  let f := physicalWord m s t x
  have size : O.card=4 := by
    dsimp only [O]
    rw [card_sdiff_of_subset ctx.inSet,ctx.size,Erdos132.TwelvePhysical.core_card ctx]
  let e : Fin 4 ≃ ↥O := (Finset.equivFinOfCardEq size).symm
  let out (i : Fin 4) : Plane := (e i).val
  let w (i : Fin 4) := f (out i)
  have inside (i : Fin 4) : out i∈A\physicalCore m.n x := by
    simpa only [hm] using (e i).property
  obtain ⟨g,hg,_,gval⟩ := rec (out 0) (inside 0)
  have coverQ := List.all_eq_true.mp full g hg
  obtain ⟨q,listed,signed⟩ := List.any_eq_true.mp coverQ
  obtain ⟨_,arms,pal,den,denNZ,num,enc⟩ := of_decide_eq_true
    (show decide (q.code=m.word ∧ g.words=q.arms ∧ m.palette=q.old.map constant ∧
      g.denominator=constant g.denominator.a ∧ g.denominator.a≠0 ∧
      g.numerator=constant (q.fresh*g.denominator.a) ∧
      ∀ i j : Fin 8,Erdos132.FieldSpoke.edge m i.val j.val=constant (core q i.val j.val))=true from signed)
  have vv := Bool.and_eq_true_iff.mp (List.all_eq_true.mp Erdos132.ElevenEightAtlas.verified q listed)
  have gramPos : 0<(gram q:ℝ) := by exact_mod_cast (of_decide_eq_true vv.1 : (0:ℤ)<gram q)
  obtain ⟨_,_,_,_,_,special,cover,bind⟩ := reg
  have coeffs := Erdos132.FieldSpoke.AnchorCover.coefficients cover
  have sep : Erdos132.FieldSpoke.separated m m.groups=true := by
    have h := ch.checked
    unfold Erdos132.FieldSpoke.Model.check at h
    simp only [Bool.and_eq_true] at h
    tauto
  have allowed (i : Fin 4) : w i∈q.arms := by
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
  have old (i j : Fin 8) : sqDist (x i.val) (x j.val)=s*(core q i.val j.val:ℝ) := by
    have h := (ch.realizes i.val (by simpa only [hm] using i.isLt) j.val (by simpa only [hm] using j.isLt)).2
    rw [enc i j] at h
    have eq : sqDist (x i.val) (x j.val)/s=(core q i.val j.val:ℝ) := by
      simpa [Erdos132.FieldSpoke.PlaneFrame.length,constant,eval] using h.symm
    simpa only [mul_comm] using (div_eq_iff sp.ne').mp eq
  have rows (i : Fin 4) (j : Fin 8) : sqDist (out i) (x j.val)=s*(spoke q (w i) j.val:ℝ) := by
    have h := spoke_at_site sp plen (ex (out i) (inside i)) (by simpa only [hm] using j.isLt)
    simpa only [decoded pal fresh] using h
  have three (i : Fin 4) (j : Fin 3) :
      sqDist (out i) (![x 0,x 1,x 2] j)=s*(spoke q (w i) j.val:ℝ) := by
    fin_cases j <;> exact rows i _
  have peers (i j : Fin 4) : (gram q:ℝ)*sqDist (out i) (out j)=s*(link q (w i) (w j):ℝ) :=
    Erdos132.ElevenEightLinkGeometry.scaled_link q _ _ _ _ _ _ _ sp (old 0 1) (old 0 2) (old 1 2) (three i) (three j)
  have injected : Function.Injective w := by
    intro i j h
    exact e.injective (Subtype.ext (inj (inside i) (inside j) h))
  have linkCap (i j : Fin 4) (ne : i≠j) : link q (w i) (w j)≤gram q*q.fresh := by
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
  exact Erdos132.TwelveEightObstruction.impossible listed allowed injected linkCap

end Erdos132.TwelveEightAtlas
#print axioms Erdos132.TwelveEightAtlas.exclude
