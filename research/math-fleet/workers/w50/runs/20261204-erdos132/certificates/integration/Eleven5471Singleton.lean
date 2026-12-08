import Eleven5471Measurements
import ConstantDistanceMoment
import FieldExceptionalSignature

noncomputable section
namespace Erdos132.ElevenHexSingleton
open scoped Classical
open Finset Erdos132.PlanarGram
open Erdos132.FieldTables
open Erdos132.FieldTables.Exceptional.Signature (old component spoke)
open Erdos132.FieldTables.Exceptional.Signature.Data (word5471)

def shell (i : Fin 6) : Fin 7 := ⟨i.val+1,by omega⟩

private theorem component_lt (i t : Nat) : component i t<4 := by
  induction i generalizing t with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ i ih => exact ih (t/4)

private theorem short {m i : Fin 7} (t : ℕ) (ne : i≠m) : spoke m.val t i.val<4 := by
  simp only [spoke,if_neg (fun h=>ne (Fin.ext h))]
  exact component_lt _ _

/-- In a singleton diameter star, three boundary spokes already have a
colour of the original hexagon. The fourth short colour hits the boundary
circle at most twice, by the two-circle intersection theorem. -/
theorem old_triple {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    (ctx : ElevenCoreContext A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j))
    {p : Plane} (outside : p∉physicalCore 7 x) (m : Fin 7) (t : ℕ)
    (star : ∀i : Fin 7,dist p (x i.val)=R (spoke m.val t i.val)) :
    ∃ a b c : Fin 6,a≠b ∧ a≠c ∧ b≠c ∧
      spoke m.val t (shell a).val<3 ∧ spoke m.val t (shell b).val<3 ∧
      spoke m.val t (shell c).val<3 := by
  classical
  let f (i : Fin 6) := x (shell i).val
  let hue (i : Fin 6) := spoke m.val t (shell i).val
  let oldSet := univ.filter (fun i : Fin 6=>hue i<3)
  let third := univ.filter (fun i : Fin 6=>hue i=3)
  let peak := univ.filter (fun i : Fin 6=>shell i=m)
  have inj : Function.Injective f := by
    intro a b h
    by_contra ne
    exact ctx.distinct _ (shell a).isLt _ (shell b).isLt
      (fun e=>ne (Fin.ext (by simpa [shell] using e))) h
  have codes : ∀i : Fin 6,old word5471 (shell i) 0=0 := by decide +kernel
  have lies (q : Plane) (hq : q∈third.image f) : dist q (x 0)=R 0 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    have ne : shell i≠0 := by intro e; have := congrArg Fin.val e; simp [shell] at this
    exact (edge (shell i) 0 ne).trans (congrArg R (codes i))
  have cover (q : Plane) (hq : q∈third.image f) : dist q p∈({R 3}:Finset ℝ) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    rw [mem_singleton,dist_comm]
    exact (star (shell i)).trans (congrArg R (mem_filter.mp hi).2)
  have ct : third.card≤2 := by
    by_contra! many
    have card : (third.image f).card=third.card := card_image_of_injective third inj
    have center := Erdos132.ConstantDistanceMoment.centered_of_few_radii (third.image f)
      (x 0) (R 0) lies p {R 3} cover (by simpa [card] using many)
    apply outside
    rw [center]
    exact mem_physicalCore.mpr ⟨0,by decide,rfl⟩
  have cp : peak.card≤1 := by
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    have e : shell i=shell j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    exact Fin.ext (by simpa [shell] using congrArg Fin.val e)
  have all : (univ : Finset (Fin 6))⊆oldSet∪(third∪peak) := by
    intro i _
    by_cases eq : shell i=m
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,eq⟩))
    have lo : hue i<4 := short t eq
    by_cases h : hue i<3
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  have sum := (card_le_card all).trans (card_union_le _ _)
  have aux := card_union_le third peak
  have six : (univ : Finset (Fin 6)).card=6 := by simp
  have enough : 2<oldSet.card := by omega
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp enough
  exact ⟨a,b,c,ab,ac,bc,(mem_filter.mp ha).2,(mem_filter.mp hb).2,(mem_filter.mp hc).2⟩

theorem singleton_profile {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    (ctx : ElevenCoreContext A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j))
    {p : Plane} (outside : p∉physicalCore 7 x) (m : Fin 7) (t : ℕ)
    (star : ∀i : Fin 7,dist p (x i.val)=R (spoke m.val t i.val)) :
    ∃ k : Fin 12,∀ i : Fin 7,sqDist p (x i.val)=(R 0)^2*(ElevenHexTrials.d k.val i.val:ℝ) := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc⟩ := old_triple ctx edge outside m t star
  let u : Fin 3 := ⟨_,ha⟩
  let v : Fin 3 := ⟨_,hb⟩
  let w : Fin 3 := ⟨_,hc⟩
  let s := (R 0)^2
  have sp : 0<s := pow_pos (ctx.positive 0 (by decide)) _
  let G := ElevenHexTrials.gram (shell a).val (shell b).val (shell c).val
  let D := ElevenHexTrials.raw (shell a).val (shell b).val (shell c).val
    (ElevenHexTrials.old u) (ElevenHexTrials.old v) (ElevenHexTrials.old w)
  have gp : 0<G := ElevenHexTrials.independent a b c ab ac bc
  have known (j : Fin 7) (k : Fin 3) (eq : spoke m.val t j.val=k.val) :
      sqDist p (x j.val)=s*(ElevenHexTrials.old k:ℝ) := by
    rw [sqDist,star j,eq]
    exact ElevenHexMeasurements.old_scale ctx edge k
  have aa := known (shell a) u rfl
  have bb := known (shell b) v rfl
  have cc := known (shell c) w rfl
  have proj (i : Fin 7) : (G:ℝ)*sqDist p (x i.val)=s*(D i.val:ℝ) :=
    ElevenHexMeasurements.projected sp (ElevenHexMeasurements.old_metric ctx edge)
      (shell a) (shell b) (shell c) i _ _ _ p aa bb cc
  have lift (i : Fin 7) (k : ℤ) := ElevenHexMeasurements.scaled_iff gp sp (proj i) k
  have pos (i : Fin 7) : 0<D i.val := by
    apply ElevenHexMeasurements.scaled_pos gp sp (proj i)
    apply sqDist_pos
    intro eq
    exact outside (mem_physicalCore.mpr ⟨i.val,i.isLt,eq.symm⟩)
  obtain ⟨k,checked⟩ := ElevenHexTrials.singleton a b c u v w ab ac bc
    ((lift (shell a) _).mp aa) ((lift (shell b) _).mp bb) ((lift (shell c) _).mp cc) pos
  exact ⟨k,fun i=>(lift i _).mpr (checked i)⟩

/-- The singleton determines both previously unmeasured radii in the
original physical palette. -/
theorem forces_palette {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    (ctx : ElevenCoreContext A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j))
    {p : Plane} (outside : p∉physicalCore 7 x) (m : Fin 7) (t : ℕ)
    (star : ∀i : Fin 7,dist p (x i.val)=R (spoke m.val t i.val)) :
    (R 4)^2=(R 0)^2*9 ∧ (R 3)^2=(R 0)^2*7 := by
  obtain ⟨k,profile⟩ := singleton_profile ctx edge outside m t star
  let s := (R 0)^2
  have sp : 0<s := pow_pos (ctx.positive 0 (by decide)) _
  have atM : spoke m.val t m.val=4 := by simp [spoke]
  have row (i : Fin 7) : (R (spoke m.val t i.val))^2=s*(ElevenHexTrials.d k.val i.val:ℝ) := by
    simpa only [sqDist,star i] using profile i
  have hm : (R 4)^2=s*(ElevenHexTrials.d k.val m.val:ℝ) := by simpa only [atM] using row m
  have strict (j : Fin 7) (ne : j≠m) : ElevenHexTrials.d k.val j.val<ElevenHexTrials.d k.val m.val := by
    have bound := short t ne
    have lt := ctx.top _ bound
    have lo := ctx.positive _ bound
    have squares : (R (spoke m.val t j.val))^2<(R 4)^2 := by nlinarith [mul_pos (sub_pos.mpr lt) (by linarith : 0<R 4+R (spoke m.val t j.val))]
    rw [row j,hm] at squares
    have result := (mul_lt_mul_left₀ sp).mp squares
    exact_mod_cast result
  obtain ⟨nine,j,seven⟩ := ElevenHexTrials.fresh k m strict
  have eq9 : (R 4)^2=s*9 := by simpa only [nine,Int.cast_ofNat] using hm
  have eq7 : (R (spoke m.val t j.val))^2=s*7 := by simpa only [seven,Int.cast_ofNat] using row j
  have ne : j≠m := by rintro rfl; omega
  have less := short t ne
  have color : spoke m.val t j.val=3 := by
    by_contra h
    let i : Fin 3 := ⟨spoke m.val t j.val,by omega⟩
    have scale := ElevenHexMeasurements.old_scale ctx edge i
    have equal : s*(ElevenHexTrials.old i:ℝ)=s*7 := scale.symm.trans eq7
    have real := mul_left_cancel₀ sp.ne' equal
    have bad : ElevenHexTrials.old i=(7:ℤ) := by exact_mod_cast real
    have safe : ∀ i : Fin 3,ElevenHexTrials.old i≠7 := by decide +kernel
    exact safe i bad
  exact ⟨eq9,by simpa only [color] using eq7⟩

end Erdos132.ElevenHexSingleton
#print axioms Erdos132.ElevenHexSingleton.old_triple
#print axioms Erdos132.ElevenHexSingleton.singleton_profile
#print axioms Erdos132.ElevenHexSingleton.forces_palette
