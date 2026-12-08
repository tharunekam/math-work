import FullCyclicGridPartition

namespace E138Regularity.Higher

/-- Every site of the full physical n-torus lies in exactly one of the
common-step rectangles. Each side lies between K and 2K, even for
coordinates in the remainder. The block coordinate and offset are both
retained, so subsequent original-coordinate restrictions can reuse them. -/
theorem full_original_torus_partition {p K n : ℕ} [Fact p.Prime]
    (kp : 0 < K) (fit : K ≤ p) (a : Fin n → ZMod p) (q : ZMod p) (nz : q ≠ 0) :
    ∃ len : Fin (p/K) → ℕ,
      (∀ b, K ≤ len b ∧ len b < 2*K ∧ b.val*K+len b ≤ p) ∧
      Function.Bijective (fun z : (b : Fin n → Fin (p/K)) × ((i : Fin n) → Fin (len (b i))) =>
        fun i => a i+q*(((z.1 i).val*K+(z.2 i).val : ℕ) : ZMod p)) := by
  classical
  obtain ⟨len, size, single⟩ := full_cyclic_grid_partition kp fit (0 : ZMod p) q nz
  let Point := (b : Fin (p/K)) × Fin (len b)
  let Cell := (b : Fin n → Fin (p/K)) × ((i : Fin n) → Fin (len (b i)))
  let unpack (z : Cell) (i : Fin n) : Point := ⟨z.1 i, z.2 i⟩
  let pack (w : Fin n → Point) : Cell := ⟨fun i => (w i).1, fun i => (w i).2⟩
  have left (z : Cell) : pack (unpack z)=z := by cases z; rfl
  have right (w : Fin n → Point) : unpack (pack w)=w := by
    funext i
    change ⟨(w i).1, (w i).2⟩ = w i
    cases w i
    rfl
  have iso : Function.Bijective unpack :=
    ⟨fun {x y} eq => (left x).symm.trans ((congrArg pack eq).trans (left y)),
      fun w => ⟨pack w, right w⟩⟩
  let value (z : Point) : ZMod p := q*((z.1.val*K+z.2.val : ℕ) : ZMod p)
  have one : Function.Bijective value := by simpa only [zero_add] using single
  have product : Function.Bijective (fun w : Fin n → Point => fun i => a i+value (w i)) := by
    constructor
    · intro u v eq
      exact funext (fun i => one.1 (add_left_cancel (congrFun eq i)))
    · intro target
      choose w hw using fun i => one.2 (target i-a i)
      refine ⟨w, ?_⟩
      funext i
      change a i+value (w i)=target i
      rw [hw]
      abel
  exact ⟨len, size, product.comp iso⟩

end E138Regularity.Higher
