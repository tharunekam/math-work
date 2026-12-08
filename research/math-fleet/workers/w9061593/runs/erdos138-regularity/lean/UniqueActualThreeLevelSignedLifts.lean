import NestedSignedIntegerClips
import TerminalInheritedGridRectification

namespace E138Regularity.Straightening

private theorem supported_integer_lift {p v n : ℤ} (lo : 0≤v-n*p) (hi : v-n*p<p) :
    v%p=v-n*p := by
  calc
    _ = ((v-n*p)+n*p)%p := congrArg (fun t : ℤ => t%p) (by ring)
    _ = (v-n*p)%p := Int.add_mul_emod_self_right _ _ _
    _ = _ := Int.emod_eq_of_lt lo hi

/-- An actual point in both inherited zero extensions belongs to precisely
one of the 3·2·2 signed branches. Both original window translations may
be arbitrary, as long as they are taken in their canonical prime interval. -/
theorem unique_three_level_signed_lifts
    {p₂ p₁ p₀ K₂ K₁ x d j Q t₂ q₂ t₁ q₁ : ℤ}
    (p2 : 0<p₂) (p1 : 0<p₁) (p0 : 0<p₀)
    (xroot : 0≤x ∧ x<p₂) (time : 0≤j ∧ j≤Q) (short : |d|*(Q+1)≤p₂)
    (fit : K₂≤p₂) (t2 : 0≤t₂ ∧ t₂<p₁) (t1 : 0≤t₁ ∧ t₁<p₀)
    (step2 : 0≤q₂) (step1 : 0≤q₁) (drift2 : q₂*K₂≤p₁) (drift1 : q₁*K₁≤p₀) :
    let y := (x+j*d)%p₂
    let z := (t₂+q₂*y)%p₁
    let w := (t₁+q₁*z)%p₀
    y<K₂ → z<K₁ →
    ∃! n : ℤ × ℤ × ℤ,
      (-1≤n.1 ∧ n.1≤1) ∧ (0≤n.2.1 ∧ n.2.1≤1) ∧ (0≤n.2.2 ∧ n.2.2≤1) ∧
      y=x+j*d-n.1*p₂ ∧ z=t₂+q₂*y-n.2.1*p₁ ∧ w=t₁+q₁*z-n.2.2*p₀ := by
  intro y z w ys zs
  have yp : 0≤y := Int.emod_nonneg _ p2.ne'
  have zp : 0≤z := Int.emod_nonneg _ p1.ne'
  obtain ⟨a,⟨al,ah,low,high⟩,ua⟩ :=
    (inherited_unique_lift (lo:=0) (hi:=K₂-1) p2 le_rfl (by omega) xroot time short).mp
      ⟨yp,by change y≤K₂-1; omega⟩
  have ya : y=x+j*d-a*p₂ := supported_integer_lift low (by omega)
  obtain ⟨b,⟨bl,bh,zb⟩,ub⟩ := unique_positive_parent_lift p1 t2 step2 ⟨yp,ys⟩ drift2
  obtain ⟨c,⟨cl,ch,wc⟩,uc⟩ := unique_positive_parent_lift p0 t1 step1 ⟨zp,zs⟩ drift1
  refine ⟨(a,b,c),⟨⟨al,ah⟩,⟨bl,bh⟩,⟨cl,ch⟩,ya,zb,wc⟩,?_⟩
  rintro ⟨a',b',c'⟩ ⟨⟨al',ah'⟩,⟨bl',bh'⟩,⟨cl',ch'⟩,ya',zb',wc'⟩
  have equalA : a'=a := ua a' ⟨al',ah',by change 0≤x+j*d-a'*p₂; rw [←ya']; exact yp,
    by change x+j*d-a'*p₂≤K₂-1; rw [←ya']; omega⟩
  exact Prod.ext equalA (Prod.ext (ub b' ⟨bl',bh',zb'⟩) (uc c' ⟨cl',ch',wc'⟩))

end E138Regularity.Straightening
