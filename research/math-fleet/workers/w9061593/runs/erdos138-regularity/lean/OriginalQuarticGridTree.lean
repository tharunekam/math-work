import OriginalCubicGridFamily

namespace E138Regularity.Higher
open Finset Complex Polynomial OMA.AP4Counting OMA.PhysicalPolarization
open scoped BigOperators

/-- Every quartic node lies on the physical disjoint grid in the incoming
prime. Its real component is chosen once for its entire cubic subtree. -/
structure OriginalQuarticGridTree {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (C E C' E' : ℕ) (β β' : ℝ) where
  L : ℕ
  child : ℕ
  prime : child.Prime
  b : Fin 3 → ZMod p
  q : ZMod p
  power : p<C*(L+2)^E
  positive : 0<L
  step_ne : q≠0
  fit : 4*(2*L)≤p
  drift : 8*(4*(2*L))*q.val≤p
  child_lower : 2*(4*(2*L))<child
  child_upper : child≤4*(4*(2*L))
  P : Finset (Option (Fin 3)) → (ZMod p)[X]
  v : Fin 4 → Bool
  a : ZMod p
  J : Finset (Fin (p/(4*(2*L))))
  degree : ∀ U, (P U).natDegree≤4
  cover : (β/(4:ℝ)^3)*(p:ℝ)≤4*(2:ℝ)^4*((4*(2*L):ℕ):ℝ)*(J.card:ℝ)
  disjoint : Function.Injective (fun z : Fin (p/(4*(2*L))) × Fin (4*(2*L)) =>
    a+q*((z.1.val*(4*(2*L))+z.2.val:ℕ):ZMod p))
  component : ↥J → ℂ → ℝ
  re_or_im : ∀ j, component j=Complex.re ∨ component j=Complex.im
  next : (j : ↥J) → @OriginalCubicGridFamily child ⟨prime⟩
    (fun z => component j (windowExtension (4*(2*L)) (originalWindowSignal P f ZMod.stdAddChar q
      (a+q*((j.val.val*(4*(2*L)):ℕ):ZMod p)) b v) z)) C' E' β'

/-- A genuine fifth cube produces a single finite tree of genuine quartic,
cubic and quadratic correlations. All three levels retain their chosen
coordinates, fields, polynomial phases, components and disjoint grids. -/
theorem genuine_fifth_cube_original_quartic_grid_tree (α : ℝ) (ap : 0<α) :
    ∃ β β' : ℝ, 0<β ∧ β≤1 ∧ 0<β' ∧ β'≤1 ∧ ∃ C E C' E' p₀ : ℕ,
      0<C ∧ 0<E ∧ 0<C' ∧ 0<E' ∧
      ∀ (p : ℕ) [Fact p.Prime], p₀≤p → ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
        (α≤𝔼 x : ZMod p, 𝔼 h : Fin 5 → ZMod p,
          ∏ w : Fin 5 → Bool, f (x+∑ j, if w j then h j else 0)) →
          Nonempty (OriginalQuarticGridTree f C E C' E' β β') := by
  classical
  obtain ⟨β,β',bp,bu,bp',bu',C,E,C',E',p₀,cp,ep,cp',ep',given⟩ :=
    power_sized_fifth_cube_straightenable_original_windows α ap
  refine ⟨β,β',bp,bu,bp',bu',C,E,C',E',p₀,cp,ep,cp',ep',?_⟩
  intro p inst host f hf mass
  letI : Fact p.Prime := inst
  obtain ⟨L,p',b,q,power,pos,nz,fit,drift,pr,lo,hi,P,v,a,J,degree,cover,sep,windows⟩ :=
    given p host f hf mass
  letI : Fact p'.Prime := ⟨pr⟩
  let K := 4*(2*L)
  let g (j : ↥J) (π : ℂ → ℝ) (z : ZMod p') : ℝ := π (windowExtension K
    (originalWindowSignal P f ZMod.stdAddChar q (a+q*((j.val.val*K:ℕ):ZMod p)) b v) z)
  have branch (j : ↥J) : ∃ π : ℂ → ℝ, (π=Complex.re ∨ π=Complex.im) ∧
      Nonempty (OriginalCubicGridFamily (g j π) C' E' β') := by
    obtain ⟨π,comp,h⟩ := windows j.val j.property
    exact ⟨π,comp,realize_original_cubic_grid_family (g j π) bp' h⟩
  choose π comp nodes using branch
  exact ⟨⟨L,p',pr,b,q,power,pos,nz,fit,drift,lo,hi,P,v,a,J,degree,cover,sep,π,comp,
    fun j => Classical.choice (nodes j)⟩⟩

/-- The leaves in the genuine original tree have positive total absolute
quadratic correlation on the ambient scale. Their total parent volume
controls loss when each terminal grid is straightened into integer pieces. -/
theorem OriginalQuarticGridTree.total {p : ℕ} [Fact p.Prime] {f : ZMod p → ℝ}
    {C E C' E' : ℕ} {β β' : ℝ} (D : OriginalQuarticGridTree f C E C' E' β β') (bp' : 0<β') :
    (β*β'*terminalCorrelationGain β'/(2:ℝ)^22)*(p:ℝ)≤
      ∑ i : ↥D.J, ∑ j : ↥(D.next i).J, ((D.next i).leaf j).score ∧
      (∑ _i : ↥D.J, D.child)≤4*p ∧ (∑ i : ↥D.J, ∑ _j : ↥(D.next i).J, (D.next i).child)≤16*p := by
  classical
  letI : Fact D.child.Prime := ⟨D.prime⟩
  let K := 4*(2*D.L)
  have realCover : (β/4096)*(p:ℝ)≤(D.J.card:ℝ)*(K:ℝ) := by
    have h := D.cover
    change (β/(4:ℝ)^3)*(p:ℝ)≤4*(2:ℝ)^4*(K:ℝ)*(D.J.card:ℝ) at h
    nlinarith only [h]
  have childLower : K≤D.child := by have h := D.child_lower; dsimp only [K]; omega
  have hc : (β/4096)*(p:ℝ)≤(D.J.card:ℝ)*(D.child:ℝ) :=
    realCover.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast childLower) (by positivity))
  have fit : K*D.J.card≤p := original_active_grid_volume D.J
  have cap : (∑ _i : ↥D.J, D.child)≤4*p := calc
    _ = D.J.card*D.child := by simp
    _ ≤ D.J.card*(4*K) := Nat.mul_le_mul_left _ D.child_upper
    _ = 4*(K*D.J.card) := by ring
    _ ≤ 4*p := Nat.mul_le_mul_left _ fit
  have ep : 0≤terminalCorrelationGain β' := by unfold terminalCorrelationGain; positivity
  have each (i : ↥D.J) := (D.next i).total bp'
  refine ⟨?_,cap,?_⟩
  · calc
      _ = (β'*terminalCorrelationGain β'/(2:ℝ)^10)*((β/4096)*(p:ℝ)) := by ring
      _ ≤ (β'*terminalCorrelationGain β'/(2:ℝ)^10)*((D.J.card:ℝ)*(D.child:ℝ)) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (∑ _i : ↥D.J, (β'*terminalCorrelationGain β'/(2:ℝ)^10)*(D.child:ℝ)) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun i _ => (each i).1)
  · calc
      _ ≤ (∑ _i : ↥D.J, 4*D.child) := Finset.sum_le_sum (fun i _ => (each i).2)
      _ = 4*(∑ _i : ↥D.J, D.child) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4*(4*p) := Nat.mul_le_mul_left _ cap
      _ = _ := by ring

end E138Regularity.Higher
