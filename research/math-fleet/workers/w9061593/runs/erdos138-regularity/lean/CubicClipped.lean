import CubicSlotSums
import CubicRunEstimate

namespace E138Regularity.Cubic

open Finset E138Regularity.Straightening E138Regularity.CubicFreezing

noncomputable def localPhase (A B : ℝ) (j : ℕ) : ℂ :=
  phase (A*(j:ℝ)^2+B*(j:ℝ))

noncomputable def orbitDiscrepancy (χ : ℕ → Fin 2) (M : ℕ) (a c p : ℤ) (j : ℕ) : ℝ :=
  balanced χ M (((a+(j:ℤ)*c)%p).toNat)

theorem clipped_value {a c p t d : ℤ} {M L r W : ℕ} (l : SlotLabel) {u : ℕ}
    (hM : (M:ℤ) < p) (eqn : (r:ℤ)*c=t*p+d)
    (mem : u ∈ slotPositions a c p d M L r W l) :
    let z := slotCoords l u
    (a+(gridPosition r W z:ℤ)*c)%p = liftedValue a c p d r W z l.2.2 := by
  intro z
  obtain ⟨_,_,lo,hi⟩ := mem_filter.mp mem
  rw [index_residue a c p t d r W z eqn]
  let y := blockStart a c p r W z+(u:ℤ)*d
  change y%p = y-l.2.2*p
  calc y%p = ((y-l.2.2*p)+l.2.2*p)%p := congrArg (fun w : ℤ => w%p) (by ring)
       _ = (y-l.2.2*p)%p := Int.add_mul_emod_self_right _ _ _
       _ = y-l.2.2*p := Int.emod_eq_of_lt (le_trans (by decide : (0:ℤ) ≤ 1) lo) (hi.trans_lt hM)

private theorem interval_as_range {V : Type*} [AddCommMonoid V] (f : ℕ → V)
    {b e : ℕ} (h : b ≤ e) :
    (∑ j ∈ Icc b e, f j) = ∑ j ∈ range (e+1-b), f (b+j) := by
  symm
  refine sum_bij (fun j _ => b+j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have := mem_range.mp hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ eq
    omega
  · intro j hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    exact ⟨j-b,mem_range.mpr (by omega),by omega⟩

/-- Apply the true quadratic freezing estimate on the interval specified
by one slot of the cyclic grid. Both the discrepancy and the complex
phase use the original, unshifted index. -/
theorem estimate_slot {M L r W : ℕ} (χ : ℕ → Fin 2) {θ X ε : ℝ}
    (hθ : 0 < θ) (half : θ ≤ 1/2) (hX : 0 ≤ X) (reserve : θ⁻¹ ≤ θ*X)
    (noWindow : ¬ ∃ V : Window M, θ*X ≤ (V.len:ℝ) ∧
      density χ M+θ ≤ density (V.colour χ) V.len)
    {a c p t d : ℤ} (hd : d ≠ 0) (hM : (M:ℤ) < p) (eqn : (r:ℤ)*c=t*p+d)
    (A B : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (l : SlotLabel)
    (scale : X ≤ ((slotPositions a c p d M L r W l).card:ℝ)^powerBudget 2)
    (large : 2/ε ≤ X) :
    let S := slotPositions a c p d M L r W l
    let idx (j : ℕ) := gridPosition r W (slotCoords l j)
    let f (j : ℕ) := orbitDiscrepancy χ M a c p (idx j)
    ‖∑ j ∈ S, (f j:ℂ)*localPhase A B (idx j)‖ + ∑ j ∈ S, f j ≤ (8*θ+ε)*(S.card:ℝ) := by
  intro S idx f
  rcases slot_interval a c p d M L r W l with empty|⟨b,e,hbe,_,interval⟩
  · change S=∅ at empty
    simp [empty]
  change S=Icc b e at interval
  let N := e+1-b
  have card : S.card=N := by rw [interval,Nat.card_Icc]
  let x := liftedValue a c p d r W (slotCoords l b) l.2.2
  have mem (j : ℕ) (hj : j<N) : b+j ∈ S := by
    rw [interval]
    change j<e+1-b at hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have liftEq (j : ℕ) : liftedValue a c p d r W (slotCoords l (b+j)) l.2.2 = x+(j:ℤ)*d := by
    simp only [x,liftedValue,blockStart,slotCoords,Nat.cast_add]
    ring
  have fit (j : ℕ) (hj : j<N) : 1 ≤ x+(j:ℤ)*d ∧ x+(j:ℤ)*d ≤ M := by
    simpa only [← liftEq] using (mem_filter.mp (mem j hj)).2.2
  have signal (j : ℕ) (hj : j<N) : f (b+j) = balanced χ M ((x+(j:ℤ)*d).toNat) := by
    simp only [f,idx,orbitDiscrepancy,clipped_value l hM eqn (mem j hj),liftEq]
  have index (j : ℕ) : (idx (b+j):ℝ) = (idx b:ℝ)+(r:ℝ)*(j:ℝ) := by
    simp only [idx,gridPosition,slotCoords,Nat.cast_add,Nat.cast_mul]
    ring
  have phaseEq (j : ℕ) : localPhase A B (idx (b+j)) =
      phase (A*((idx b:ℝ)+(r:ℝ)*(j:ℝ))^2+B*((idx b:ℝ)+(r:ℝ)*(j:ℝ))) := by
    rw [localPhase,index]
  have scaleN : X ≤ (N:ℝ)^powerBudget 2 := by simpa only [← card] using scale
  have bound := bounded_quadratic_run χ hθ half hX reserve noWindow hd fit A B (idx b:ℝ) r
    hε hε1 (large.trans scaleN) scaleN
  rw [card,interval,interval_as_range _ hbe,interval_as_range _ hbe]
  change ‖∑ j ∈ range N, (f (b+j):ℂ)*localPhase A B (idx (b+j))‖+
    ∑ j ∈ range N, f (b+j) ≤ _
  have eqR : (∑ j ∈ range N, f (b+j)) = ∑ j ∈ range N, balanced χ M ((x+(j:ℤ)*d).toNat) :=
    sum_congr rfl (fun j hj => signal j (mem_range.mp hj))
  have eqC : (∑ j ∈ range N, (f (b+j):ℂ)*localPhase A B (idx (b+j))) =
    ∑ j ∈ range N, (balanced χ M ((x+(j:ℤ)*d).toNat):ℂ)*
      phase (A*((idx b:ℝ)+(r:ℝ)*(j:ℝ))^2+B*((idx b:ℝ)+(r:ℝ)*(j:ℝ))) :=
    sum_congr rfl (fun j hj => by rw [signal j (mem_range.mp hj),phaseEq])
  rw [eqR,eqC]
  exact bound

end E138Regularity.Cubic
