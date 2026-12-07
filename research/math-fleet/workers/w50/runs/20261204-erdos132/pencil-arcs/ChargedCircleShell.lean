import SharpCircleExceptions
import Ranking

namespace PinnedPencils.ArcIncidence
open Finset
open scoped Classical
open Erdos132.DiskBoundaryOrder (Vec dot sq)
open Erdos132.SharpCircleExceptions (circle_tight_card)

abbrev Point := EuclideanSpace ℝ (Fin 2)

noncomputable abbrev lengthSpectrum (A : Finset Point) : Finset ℝ :=
  A.offDiag.image (fun p=>dist p.1 p.2)

private def vec (o x : Point) : Vec := (x 0-o 0,x 1-o 1)

private theorem vec_inj (o : Point) : Function.Injective (vec o) := by
  intro x y eq
  have h₁ := congrArg Prod.fst eq
  have h₂ := congrArg Prod.snd eq
  change x 0-o 0=y 0-o 0 at h₁
  change x 1-o 1=y 1-o 1 at h₂
  ext i
  fin_cases i
  · linarith
  · linarith

private theorem vec_sq (o x : Point) : sq (vec o x)=(dist x o)^2 := by
  have id : dist x o^2=(x 0-o 0)^2+(x 1-o 1)^2 := by
    simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs]
  rw [id]
  dsimp [sq,dot,vec]
  ring

private theorem power (o v x : Point) :
    2*dot (vec o v) (vec o x)=(dist x o)^2+(dist v o)^2-(dist x v)^2 := by
  rw [←vec_sq o x,←vec_sq o v,←vec_sq v x]
  dsimp [vec,sq,dot]
  ring

/-- Includes the zero distance exactly when the centre belongs to A. -/
noncomputable abbrev pinnedSpectrum (A : Finset Point) (v : Point) : Finset ℝ :=
  A.image (fun x=>dist x v)

/-- Each selected radius has fewer than K larger distinct values from
its own centre to the target set. The two finite sets may be unrelated. -/
def LocalUpper (A W : Finset Point) (P : Point→Finset ℝ) (K : ℕ) : Prop :=
  ∀v∈W,∀s∈P v,((pinnedSpectrum A v).filter (s<·)).card<K

theorem local_of_global (A W : Finset Point) (wa : W⊆A) (P : Finset ℝ) (K : ℕ)
    (topA : P⊆top K (lengthSpectrum A)) : LocalUpper A W (fun _=>P) K := by
  classical
  intro v vW s sp
  obtain ⟨realized,upper⟩ := mem_top.mp (topA sp)
  have spos : 0≤s := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp realized
    exact dist_nonneg
  have incl : (pinnedSpectrum A v).filter (s<·)⊆(lengthSpectrum A).filter (s<·) := by
    intro d hd
    obtain ⟨witnessed,large⟩ := mem_filter.mp hd
    obtain ⟨x,xa,rfl⟩ := mem_image.mp witnessed
    exact mem_filter.mpr ⟨mem_image.mpr
      ⟨(x,v),mem_offDiag.mpr ⟨xa,wa vW,dist_pos.mp (spos.trans_lt large)⟩,rfl⟩,large⟩
  exact lt_of_le_of_lt (card_le_card incl) upper

/-- At a fixed centre v, each longer value excludes at most two sites from
one prescribed circle around a different centre o. -/
private theorem missing_card (A : Finset Point) {o v : Point} (different : o≠v)
    (r s : ℝ) :
    (A.filter (fun x=>dist x o=r ∧ s<dist x v)).card≤2*((pinnedSpectrum A v).filter (s<·)).card := by
  classical
  let E := A.filter (fun x=>dist x o=r ∧ s<dist x v)
  have into (x : Point) (hx : x∈E) : dist x v∈(pinnedSpectrum A v).filter (s<·) := by
    obtain ⟨xA,_,lt⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ xA,lt⟩
  have fibre (d : ℝ) (_ : d∈(pinnedSpectrum A v).filter (s<·)) :
      (E.filter (fun x=>dist x v=d)).card≤2 := by
    by_contra! big
    obtain ⟨a,b,z,ha,hb,hz,ab,az,bz⟩ := two_lt_card_iff.mp big
    have metrics {x : Point} (hx : x∈E.filter (fun y=>dist y v=d)) :
        dist x o=r ∧ dist x v=d :=
      ⟨(mem_filter.mp (mem_filter.mp hx).1).2.1,(mem_filter.mp hx).2⟩
    obtain ⟨ao,av⟩ := metrics ha
    obtain ⟨bo,bv⟩ := metrics hb
    obtain ⟨zo,zv⟩ := metrics hz
    exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      (V:=Point) finrank_euclideanSpace_fin different ab ao bo zo av bv zv).elim
      (Ne.symm az) (Ne.symm bz)
  exact card_le_mul_card_image_of_maps_to into 2 fibre

/-- A charged site on the r-shell of o has some other selected centre
closer or equally far, whose distance is in the upper-ranked palette. -/
noncomputable def localCharge (A W : Finset Point) (P : Point→Finset ℝ) (o : Point) (r : ℝ) :=
  A.filter (fun y=>dist y o=r ∧ ∃v∈W,v≠o ∧ dist y v∈P v ∧ dist y v≤r)

/-- Uniformly few sites can be charged to a fixed centre and radius. This
uses ordinary circle intersections and the upper rank, with no sampling. -/
theorem local_charge_card (A W : Finset Point) (P : Point→Finset ℝ) (K : ℕ)
    (upper : LocalUpper A W P K) (o : Point) (r : ℝ) :
    (localCharge A W P o r).card≤2*(2*(K-1)+1) := by
  classical
  let E := A.filter (fun x=>dist x o=r)
  let Y := localCharge A W P o r
  let V := (vec o)
  let X := E.image V
  have sub : Y.image V⊆X := by
    apply image_subset_image
    intro x hx
    obtain ⟨xA,rad,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xA,rad⟩
  have onCircle (z : Vec) (hz : z∈X) : sq z=r^2 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [vec_sq,(mem_filter.mp hx).2]
  have cost (z : Vec) (hz : z∈Y.image V) :
      ∃q t,0<t ∧ dot q z=t ∧ (X.filter (fun u=>dot q u<t)).card≤2*(K-1) := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨yA,yr,v,vW,ne,pr,smaller⟩ := mem_filter.mp hy
    let s := dist y v
    let t := (r^2+(dist v o)^2-s^2)/2
    have dpos := dist_pos.mpr ne
    have rs : s^2≤r^2 := (sq_le_sq₀ dist_nonneg (dist_nonneg.trans smaller)).mpr smaller
    have tp : 0<t := by
      dsimp [t]
      nlinarith only [rs,sq_pos_of_pos dpos]
    have dotEq : dot (vec o v) (V y)=t := by
      have h := power o v y
      rw [yr] at h
      change 2*dot (vec o v) (V y)=r^2+(dist v o)^2-s^2 at h
      dsimp [t]
      linarith
    refine ⟨vec o v,t,tp,dotEq,?_⟩
    let longer := A.filter (fun x=>dist x o=r ∧ s<dist x v)
    have outside : X.filter (fun u=>dot (vec o v) u<t) ⊆ longer.image V := by
      intro u hu
      obtain ⟨ux,lt⟩ := mem_filter.mp hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ux
      obtain ⟨xA,xr⟩ := mem_filter.mp hx
      have id := power o v x
      rw [xr] at id
      have more : s<dist x v := by
        by_contra! rev
        have less := (sq_le_sq₀ dist_nonneg (dist_nonneg : 0≤dist y v)).mpr rev
        change dot (vec o v) (vec o x)<(r^2+(dist v o)^2-s^2)/2 at lt
        nlinarith only [lt,id,less]
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨xA,xr,more⟩,rfl⟩
    have small := missing_card A (Ne.symm ne) r s
    have level := upper v vW s pr
    change ((pinnedSpectrum A v).filter (s<·)).card<K at level
    have cap : ((pinnedSpectrum A v).filter (s<·)).card≤K-1 := by omega
    exact ((card_le_card outside).trans card_image_le).trans
      (small.trans (Nat.mul_le_mul_left 2 cap))
  have result := circle_tight_card X (Y.image V) sub (r^2) onCircle (2*(K-1)) cost
  rwa [card_image_of_injective _ (vec_inj o)] at result

/-- The common Euclidean palette is retained for the canonical rank consumers. -/
noncomputable abbrev charged (A W : Finset Point) (P : Finset ℝ) (o : Point) (r : ℝ) :=
  localCharge A W (fun _=>P) o r

theorem charged_card (A W : Finset Point) (wa : W⊆A) (P : Finset ℝ) (K : ℕ)
    (upper : P⊆top K (lengthSpectrum A)) (o : Point) (r : ℝ) :
    (charged A W P o r).card≤2*(2*(K-1)+1) :=
  local_charge_card A W (fun _=>P) K (local_of_global A W wa P K upper) o r

end PinnedPencils.ArcIncidence
#print axioms PinnedPencils.ArcIncidence.charged_card
#print axioms PinnedPencils.ArcIncidence.local_charge_card
