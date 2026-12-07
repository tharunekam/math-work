import CollinearPaletteTriple
import ExtensionAnchors

namespace Erdos132.CollinearPalette
open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane sqDist sqDist_coords)
open Erdos132.ExtensionAnchors (det heron heron_eq equal_radii)

noncomputable def parameter (a b x : Plane) : ℝ :=
  if b 0-a 0=0 then (x 1-a 1)/(b 1-a 1) else (x 0-a 0)/(b 0-a 0)

private theorem parameter_coords {a b x : Plane} (distinct : a≠b) (flat : det a b x=0) :
    x 0 = a 0 + parameter a b x*(b 0-a 0) ∧
    x 1 = a 1 + parameter a b x*(b 1-a 1) := by
  unfold det at flat
  by_cases dx : b 0-a 0=0
  · have dy : b 1-a 1≠0 := by
      intro z
      apply distinct
      ext i
      fin_cases i
      · change a 0=b 0
        linarith
      · change a 1=b 1
        linarith
    have hz : x 0-a 0=0 := by
      have eq : (b 1-a 1)*(x 0-a 0)=0 := by rw [dx] at flat; linarith
      exact (mul_eq_zero.mp eq).resolve_left dy
    simp only [parameter,if_pos dx,dx,mul_zero,add_zero]
    constructor
    · linarith
    · field_simp [dy]
      <;> ring
  · simp only [parameter,if_neg dx]
    constructor
    · field_simp [dx]
      <;> ring
    · field_simp [dx]
      <;> nlinarith [flat]

private theorem parameter_metric {a b x y : Plane} (distinct : a≠b)
    (fx : det a b x=0) (fy : det a b y=0) :
    dist x y = |parameter a b x * dist a b - parameter a b y * dist a b| := by
  obtain ⟨x0,x1⟩ := parameter_coords distinct fx
  obtain ⟨y0,y1⟩ := parameter_coords distinct fy
  let t := parameter a b x
  let u := parameter a b y
  change dist x y = |t*dist a b-u*dist a b|
  have factor : sqDist x y=(t-u)^2*sqDist a b := by
    rw [sqDist_coords,sqDist_coords]
    change x 0=a 0+t*(b 0-a 0) at x0
    change x 1=a 1+t*(b 1-a 1) at x1
    change y 0=a 0+u*(b 0-a 0) at y0
    change y 1=a 1+u*(b 1-a 1) at y1
    rw [x0,x1,y0,y1]
    ring
  rw [←sub_mul,abs_mul,abs_of_nonneg dist_nonneg]
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
  rw [mul_pow,sq_abs]
  exact factor

theorem observer_det {a b x y v : Plane} (distinct : a≠b) (xy : x≠y)
    (fx : det a b x=0) (fy : det a b y=0) (nonflat : det a b v≠0) :
    det x y v≠0 := by
  let t := parameter a b x
  let u := parameter a b y
  obtain ⟨x0,x1⟩ := parameter_coords distinct fx
  obtain ⟨y0,y1⟩ := parameter_coords distinct fy
  have ne : u-t≠0 := by
    intro eq
    have tau : parameter a b x=parameter a b y := by change t=u; linarith
    apply xy
    ext i
    fin_cases i
    · exact x0.trans ((congrArg (fun w=>a 0+w*(b 0-a 0)) tau).trans y0.symm)
    · exact x1.trans ((congrArg (fun w=>a 1+w*(b 1-a 1)) tau).trans y1.symm)
  have law : det x y v=(u-t)*det a b v := by
    simp only [det]
    change x 0=a 0+t*(b 0-a 0) at x0
    change x 1=a 1+t*(b 1-a 1) at x1
    change y 0=a 0+u*(b 0-a 0) at y0
    change y 1=a 1+u*(b 1-a 1) at y1
    rw [x0,x1,y0,y1]
    ring
  rw [law]
  exact mul_ne_zero ne nonflat

theorem strict_gap {p x y : Plane} (triangle : det x y p≠0) :
    |dist p x-dist p y|<dist x y := by
  have first : dist p x-dist p y≤dist x y := by
    have h := dist_triangle p y x
    rw [dist_comm y x] at h
    linarith
  have second : dist p y-dist p x≤dist x y := by linarith [dist_triangle p x y]
  have g := heron_eq x y p
  have nonzero : heron (sqDist x y) (sqDist x p) (sqDist y p) ≠ 0 := by
    rw [g]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ triangle)
  have leftEq : dist p x-dist p y ≠ dist x y := by
    intro h
    apply nonzero
    have t : dist x p = dist x y + dist y p := by
      rw [dist_comm x p,dist_comm y p]
      linarith
    simp only [heron,sqDist,t]
    ring
  have rightEq : dist p y-dist p x ≠ dist x y := by
    intro h
    apply nonzero
    have t : dist y p = dist x y + dist x p := by
      rw [dist_comm y p,dist_comm x p]
      linarith
    simp only [heron,sqDist,t]
    ring
  exact abs_lt.mpr ⟨by linarith [lt_of_le_of_ne second rightEq],lt_of_le_of_ne first leftEq⟩

structure Chart (S : Finset Plane) where
  coordinate : Plane → ℝ
  zero : 0 ∈ S.image coordinate
  nonneg : ∀ x∈S, 0≤coordinate x
  metric : ∀ x∈S, ∀ y∈S, dist x y=|coordinate x-coordinate y|

private noncomputable def shiftChart {S : Finset Plane} (hne : S.Nonempty)
    (f : Plane → ℝ) (metric : ∀ x∈S, ∀ y∈S, dist x y=|f x-f y|) : Chart S := by
  classical
  let I := S.image f
  have ne : I.Nonempty := hne.image f
  let base := I.min' ne
  have mb : base∈I := Finset.min'_mem _ _
  refine ⟨fun x => f x-base,?_,?_,?_⟩
  · obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp mb
    exact Finset.mem_image.mpr ⟨x,hx,sub_eq_zero.mpr eq⟩
  · intro x hx
    exact sub_nonneg.mpr (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  · intro x hx y hy
    rw [metric x hx y hy]
    congr 1
    ring

noncomputable def lineChart {S : Finset Plane} (hne : S.Nonempty) {a b : Plane}
    (distinct : a≠b) (flat : ∀ x∈S, det a b x=0) : Chart S :=
  shiftChart hne (fun x=>parameter a b x * dist a b)
    (fun x hx y hy => parameter_metric distinct (flat x hx) (flat y hy))

theorem Chart.image_card {S : Finset Plane} (f : Chart S) : (S.image f.coordinate).card=S.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy eq
  apply dist_eq_zero.mp
  rw [f.metric x hx y hy,eq,sub_self,abs_zero]

theorem Chart.row_lengths {S : Finset Plane} (f : Chart S) {D : Finset ℝ}
    (labels : ∀ x∈S, ∀ y∈S, x≠y → dist x y∈D) :
    ∀ r∈S.image f.coordinate, ∀ s∈S.image f.coordinate, r≠s → |r-s|∈D := by
  intro r hr s hs ne
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
  rw [←f.metric x hx y hy]
  exact labels x hx y hy (fun h=>ne (congrArg f.coordinate h))

theorem Chart.card_le {S : Finset Plane} (f : Chart S) {D : Finset ℝ}
    (labels : ∀ x∈S, ∀ y∈S, x≠y → dist x y∈D) : S.card≤D.card+1 := by
  classical
  let I := S.image f.coordinate
  have inside : I.erase 0⊆D := by
    intro r hr
    obtain ⟨nz,mem⟩ := Finset.mem_erase.mp hr
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp mem
    have nonneg : 0≤r := eq ▸ f.nonneg x hx
    simpa only [sub_zero,abs_of_nonneg nonneg] using f.row_lengths labels r mem 0 f.zero nz
  have card := Finset.card_le_card inside
  rw [Finset.card_erase_of_mem f.zero] at card
  change (S.image f.coordinate).card-1≤D.card at card
  rw [f.image_card] at card
  omega
end Erdos132.CollinearPalette
#print axioms Erdos132.CollinearPalette.lineChart
#print axioms Erdos132.CollinearPalette.Chart.card_le
