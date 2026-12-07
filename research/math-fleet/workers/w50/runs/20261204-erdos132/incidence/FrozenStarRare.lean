import ReflectionCanonicalRare
import PlanarGram

namespace Erdos132.FrozenStarRare
open Finset OMA.S_erdos_132 Erdos132.PlanarGram
open scoped Classical BigOperators

private def area (a b c : ℝ) := 2*a*b+2*a*c+2*b*c-a^2-b^2-c^2

/-- The common squared radius of three distinct equidistant sites is fixed by
their three mutual squared distances. The second centre and triangle are free
to move, and no orientation or normalization is imposed. -/
theorem radius_rigid {c x y z c' x' y' z' : Plane} {D E : ℝ}
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (cx : sqDist c x=D) (cy : sqDist c y=D) (cz : sqDist c z=D)
    (ex : sqDist c' x'=E) (ey : sqDist c' y'=E) (ez : sqDist c' z'=E)
    (px : sqDist x' y'=sqDist x y) (py : sqDist x' z'=sqDist x z)
    (pz : sqDist y' z'=sqDist y z) : D=E := by
  let a := sqDist x y
  let b := sqDist x z
  let d := sqDist y z
  have formula (v : ℝ) : gramPolynomial v v v a b d=2*(v*area a b d-a*b*d) := by
    unfold gramPolynomial area
    ring
  have old := gram_eq_zero c x y z
  have next := gram_eq_zero c' x' y' z'
  rw [cx,cy,cz] at old
  rw [ex,ey,ez,px,py,pz] at next
  change gramPolynomial D D D a b d=0 at old
  change gramPolynomial E E E a b d=0 at next
  rw [formula] at old next
  have prod : a*b*d≠0 := mul_ne_zero (mul_ne_zero (sqDist_pos xy).ne' (sqDist_pos xz).ne')
    (sqDist_pos yz).ne'
  have ar : area a b d≠0 := by
    intro zero
    rw [zero] at old
    apply prod
    linarith only [old]
  have h : (D-E)*area a b d=0 := by linear_combination (old-next)/2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ar)

/-- In a star whose spokes form the complete marked class, every marked
length occurs at most twice in the actual canonical spectrum. Even when
there are fewer than two isolated sites the estimate remains quantitative. -/
theorem density (A : Finset Plane) (c : Plane) (f : Plane→Plane) (M : Finset ℝ) (h : ℝ)
    (hc : c∈A) (hn : 2≤A.card) (h1 : h≠1)
    (spoke : ∀ e∈A.offDiag, dist e.1 e.2∈M → e.1=c ∨ e.2=c)
    (realized : ∀ d∈M, ∃ z∈A, c≠z ∧ dist c z=d)
    (measured : ∀ e∈A.offDiag, sqDist (f e.1) (f e.2)=
      if dist e.1 e.2∈M then h*sqDist e.1 e.2 else sqDist e.1 e.2) :
    M⊆rareDistances A ∧ ((A.erase c).filter (fun z => dist c z∈M)).card ≤
      2*(rareDistances A).card := by
  classical
  let O := (A.erase c).filter (fun z => dist c z∈M)
  have frozen {x y : Plane} (hx : x∈O) (hy : y∈O) (ne : x≠y) :
      sqDist (f x) (f y)=sqDist x y := by
    obtain ⟨nx,xa⟩ := mem_erase.mp (mem_filter.mp hx).1
    obtain ⟨ny,ya⟩ := mem_erase.mp (mem_filter.mp hy).1
    have edge := (mem_offDiag.mpr ⟨xa,ya,ne⟩ : (x,y)∈A.offDiag)
    have nm : dist x y∉M := fun dm => (spoke (x,y) edge dm).elim nx ny
    simpa only [if_neg nm] using measured (x,y) edge
  have moved {x : Plane} (hx : x∈O) :
      sqDist (f c) (f x)=h*sqDist c x := by
    obtain ⟨hx',marked⟩ := mem_filter.mp hx
    obtain ⟨ne,xa⟩ := mem_erase.mp hx'
    simpa only [if_pos marked] using measured (c,x) (mem_offDiag.mpr ⟨hc,xa,ne.symm⟩)
  have fiber (d : ℝ) : (O.filter (fun x => dist c x=d)).card≤2 := by
    let S := O.filter (fun x => dist c x=d)
    change S.card≤2
    by_contra! big
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<S.card)
    have erase := Finset.card_erase_add_one hx
    obtain ⟨y,hy,z,hz,yz⟩ := Finset.one_lt_card.mp (by omega : 1<(S.erase x).card)
    obtain ⟨yx,hy'⟩ := mem_erase.mp hy
    obtain ⟨zx,hz'⟩ := mem_erase.mp hz
    obtain ⟨xO,xd⟩ := mem_filter.mp hx
    obtain ⟨yO,yd⟩ := mem_filter.mp hy'
    obtain ⟨zO,zd⟩ := mem_filter.mp hz'
    have x2 : sqDist c x=d^2 := congrArg (fun r : ℝ => r^2) xd
    have y2 : sqDist c y=d^2 := congrArg (fun r : ℝ => r^2) yd
    have z2 : sqDist c z=d^2 := congrArg (fun r : ℝ => r^2) zd
    have dh := radius_rigid yx.symm zx.symm yz x2 y2 z2
      ((moved xO).trans (congrArg (h*·) x2))
      ((moved yO).trans (congrArg (h*·) y2))
      ((moved zO).trans (congrArg (h*·) z2))
      (frozen xO yO yx.symm) (frozen xO zO zx.symm) (frozen yO zO yz)
    have cx := (mem_erase.mp (mem_filter.mp xO).1).1.symm
    have pos : 0<d^2 := x2 ▸ sqDist_pos cx
    have bad : (h-1)*d^2=0 := by linear_combination -dh
    exact h1 (sub_eq_zero.mp ((mul_eq_zero.mp bad).resolve_right pos.ne'))
  have rare : M⊆rareDistances A := by
    intro d hd
    obtain ⟨z,hz,cz,eq⟩ := realized d hd
    let F := O.filter (fun x => dist c x=d)
    let E := F.image (fun x => (c,x))
    apply (ReflectionCanonicalRare.two_edge_cover (p:=(c,z)) (mem_offDiag.mpr ⟨hc,hz,cz⟩)
      eq hn E (Finset.card_image_le.trans (fiber d)) ?_).2
    have member {x : Plane} (xa : x∈A) (xc : x≠c) (same : dist c x=d) : (c,x)∈E := by
      refine mem_image.mpr ⟨x,mem_filter.mpr ⟨?_,same⟩,rfl⟩
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨xc,xa⟩,same.symm ▸ hd⟩
    rintro ⟨x,y⟩ he ed
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp he
    rcases spoke (x,y) he (ed.symm ▸ hd) with xc|yc
    · change x=c at xc
      subst x
      exact Or.inl (member hy ne.symm ed)
    · change y=c at yc
      subst y
      exact Or.inr (member hx ne ((dist_comm _ _).trans ed))
  refine ⟨rare,?_⟩
  change O.card≤2*(rareDistances A).card
  calc
    O.card = ∑ d∈M,(O.filter (fun z => dist c z=d)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      exact fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ _d∈M,2 := Finset.sum_le_sum (fun d _ => fiber d)
    _ = 2*M.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card rare)

end Erdos132.FrozenStarRare
#print axioms Erdos132.FrozenStarRare.radius_rigid
#print axioms Erdos132.FrozenStarRare.density
