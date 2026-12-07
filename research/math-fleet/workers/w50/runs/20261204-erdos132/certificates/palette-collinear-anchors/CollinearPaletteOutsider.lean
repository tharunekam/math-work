import CollinearPaletteGeometry

namespace Erdos132.CollinearPalette
open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ExtensionAnchors (det equal_radii reconstruct enumerate)

/-- Every subset larger than the whole distance palette has a noncollinear
triple whenever the full configuration has more than k+1 sites. -/
theorem find_triangle {A T : Finset Plane} {D : Finset ℝ} (sub : T⊆A)
    (labels : ∀ x∈A, ∀ y∈A, x≠y → dist x y∈D)
    (ambient : D.card+1<A.card) (enough : D.card<T.card) (three : 3≤T.card) :
    ∃ a∈T, ∃ b∈T, ∃ c∈T, det a b c≠0 := by
  classical
  by_contra! flat
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1<T.card by omega)
  have line (x : Plane) (hx : x∈T) := flat a ha b hb x hx
  let f := lineChart (⟨a,ha⟩ : T.Nonempty) ab line
  obtain ⟨v,hv,off⟩ : ∃ v∈A, det a b v≠0 := by
    by_contra! full
    let all := lineChart (⟨a,sub ha⟩ : A.Nonempty) ab full
    exact (Nat.not_le_of_gt ambient) (all.card_le labels)
  let X := T.image f.coordinate
  have room : D.card<X.card := by
    change D.card<(T.image f.coordinate).card
    rwa [f.image_card]
  have nthree : 3≤X.card := by
    change 3≤(T.image f.coordinate).card
    rwa [f.image_card]
  have xpos (r : ℝ) (hr : r∈X) : 0≤r := by
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hr
    exact eq ▸ f.nonneg x hx
  have inside (x : Plane) (hx : x∈T) (y : Plane) (hy : y∈T) (ne : x≠y) :=
    labels x (sub hx) y (sub hy) ne
  obtain ⟨δ,positive,delta,double,sep⟩ :=
    separated_triple X D f.zero xpos nthree (f.row_lengths inside) room
  obtain ⟨x,hx,xx⟩ := Finset.mem_image.mp f.zero
  obtain ⟨y,hy,yy⟩ := Finset.mem_image.mp delta
  obtain ⟨z,hz,zz⟩ := Finset.mem_image.mp double
  have xy : x≠y := by intro eq; have := congrArg f.coordinate eq; linarith
  have yz : y≠z := by intro eq; have := congrArg f.coordinate eq; linarith
  have xz : x≠z := by intro eq; have := congrArg f.coordinate eq; linarith
  have lenxy : dist x y=δ := by
    rw [f.metric x hx y hy,xx,yy,zero_sub,abs_neg,abs_of_pos positive]
  have lenyz : dist y z=δ := by
    rw [f.metric y hy z hz,yy,zz,show δ-2*δ = -δ by ring,abs_neg,abs_of_pos positive]
  have spoke (w : Plane) (hw : w∈T) : dist v w∈D := by
    apply labels v hv w (sub hw)
    intro eq
    exact off (by simpa only [eq] using line w hw)
  have strictxy := strict_gap (observer_det ab xy (line x hx) (line y hy) off)
  have strictyz := strict_gap (observer_det ab yz (line y hy) (line z hz) off)
  rw [lenxy] at strictxy
  rw [lenyz] at strictyz
  obtain ⟨s,t⟩ := three_spokes sep (spoke x hx) (spoke y hy) (spoke z hz) strictxy strictyz
  have noncol := equal_radii v x y z xy xz yz
    (congrArg (fun u : ℝ=>u^2) s) (congrArg (fun u : ℝ=>u^2) t)
  exact noncol (flat x hx y hy z hz)

/-- A measured point above any qualifying core is in the finite
circumcenter-or-trilateration list. The core hypotheses are solely counts and
membership of actual squared distances; there are no anchor masks to assume. -/
theorem outsider {B : Finset Plane} {old fresh : Finset ℝ} (p : Plane)
    (core : ∀ x∈B, ∀ y∈B, x≠y → sqDist x y∈old)
    (labels : ∀ x∈B, sqDist p x∈old ∨ sqDist p x∈fresh)
    (two : 2≤old.card) (ambient : old.card+1<B.card)
    (room : old.card+2*fresh.card<B.card) :
    ∃ a∈B, ∃ b∈B, ∃ c∈B, det a b c≠0 ∧
      (p=reconstruct a b c 0 0 0 ∨
       ∃ r∈old, ∃ s∈old, ∃ t∈old, p=reconstruct a b c r s t) := by
  classical
  let D := old.image Real.sqrt
  have budget : D.card≤old.card := Finset.card_image_le
  have measured (x : Plane) (hx : x∈B) (y : Plane) (hy : y∈B) (ne : x≠y) :
      dist x y∈D := by
    exact Finset.mem_image.mpr ⟨sqDist x y,core x hx y hy ne,Real.sqrt_sq dist_nonneg⟩
  apply enumerate B p old fresh (fun _=>2) labels (fun _ _ h=>h)
  intro T sub cap
  have total : (∑ _t∈fresh, (2 : ℕ))=2*fresh.card := by simp [Nat.mul_comm]
  rw [total] at cap
  exact find_triangle sub measured (by omega) (by omega) (by omega)

theorem ten_seven {B : Finset Plane} {old fresh : Finset ℝ} (p : Plane)
    (size : B.card=10) (fiveSix : old.card=5 ∨ old.card=6)
    (palette : fresh.card≤7-old.card)
    (core : ∀ x∈B, ∀ y∈B, x≠y → sqDist x y∈old)
    (labels : ∀ x∈B, sqDist p x∈old ∨ sqDist p x∈fresh) :
    ∃ a∈B, ∃ b∈B, ∃ c∈B, det a b c≠0 ∧
      (p=reconstruct a b c 0 0 0 ∨
       ∃ r∈old, ∃ s∈old, ∃ t∈old, p=reconstruct a b c r s t) := by
  exact outsider p core labels (by omega) (by omega) (by omega)

end Erdos132.CollinearPalette
#print axioms Erdos132.CollinearPalette.find_triangle
#print axioms Erdos132.CollinearPalette.outsider
#print axioms Erdos132.CollinearPalette.ten_seven
