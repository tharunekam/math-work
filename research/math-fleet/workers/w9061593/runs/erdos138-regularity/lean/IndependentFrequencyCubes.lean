import CountingFrequencyCubePairs

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators
open Classical

private theorem tuple_mean_head {X : Type*} [Fintype X] {m : ℕ} (F : (Fin (m+1) → X) → ℝ) :
    (𝔼 z, F z) = 𝔼 x : X, 𝔼 t : Fin m → X, F (Fin.cons x t) := by
  classical
  calc
    _ = 𝔼 z : X × (Fin m → X), F (Fin.cons z.1 z.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (m+1) => X) _ _ (fun _ => rfl)).symm
    _ = _ := by simpa only [univ_product_univ] using
      expect_product' (univ:Finset X) (univ:Finset (Fin m → X)) (fun x t => F (Fin.cons x t))

private theorem tuple_mean_three {X : Type*} [Fintype X] (F : X×(X×X) → ℝ) :
    (𝔼 z : X×(X×X), F z)=𝔼 x : X, 𝔼 y : X, 𝔼 h : X, F (x,(y,h)) := by
  classical
  have pair (x : X) : (𝔼 u : X×X, F (x,u))=𝔼 y : X, 𝔼 h : X, F (x,(y,h)) := by
    simpa only [univ_product_univ] using
      expect_product' (univ:Finset X) (univ:Finset X) (fun y h => F (x,(y,h)))
  calc
    _ = 𝔼 x : X, 𝔼 u : X×X, F (x,u) := by
      simpa only [univ_product_univ] using
        expect_product' (univ:Finset X) (univ:Finset (X×X)) (fun x u => F (x,u))
    _ = _ := by simp only [pair]

private theorem cyclic_configuration_flat {p : ℕ} [NeZero p] (m : ℕ)
    (F : (Fin m → ZMod p) → (Fin m → ZMod p) → (Fin m → ZMod p) → ℝ) :
    cyclicConfigurationAverage m F = 𝔼 z : Fin m → ZMod p × (ZMod p × ZMod p),
      F (fun j => (z j).2.1) (fun j => (z j).2.2-(z j).2.1) (fun j => (z j).1) := by
  classical
  induction m with
  | zero =>
    have line (w : Fin 0 → ZMod p) : w=Fin.elim0 := Subsingleton.elim _ _
    rw [cyclicConfigurationAverage]
    have one (v : Fin 0 → ZMod p × (ZMod p × ZMod p)) :
        F (fun j => (v j).2.1) (fun j => (v j).2.2-(v j).2.1) (fun j => (v j).1)=
          F Fin.elim0 Fin.elim0 Fin.elim0 := by rw [line (fun j => (v j).2.1),line (fun j => (v j).2.2-(v j).2.1),line (fun j => (v j).1)]
    simp only [one,Fintype.expect_const]
  | succ m ih =>
    rw [cyclicConfigurationAverage,tuple_mean_head,tuple_mean_three]
    simp_rw [ih]
    have pos (d x y : ZMod p) (z : Fin m → ZMod p × (ZMod p × ZMod p)) :
        Fin.cons x (fun j => (z j).2.1) = (fun j => (Fin.cons (d,(x,y)) z j).2.1) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    have slide (d x y : ZMod p) (z : Fin m → ZMod p × (ZMod p × ZMod p)) :
        Fin.cons (y-x) (fun j => (z j).2.2-(z j).2.1) =
          (fun j => (Fin.cons (d,(x,y)) z j).2.2-(Fin.cons (d,(x,y)) z j).2.1) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    have side (d x y : ZMod p) (z : Fin m → ZMod p × (ZMod p × ZMod p)) :
        Fin.cons d (fun j => (z j).1) = (fun j => (Fin.cons (d,(x,y)) z j).1) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    simp only [← pos,← slide,← side]

/-- Sampling with the slide equal to second origin minus first origin
makes the two origins and the side vector independent and uniform. -/
theorem independent_frequency_cube_origins {p : ℕ} [NeZero p] (m : ℕ)
    (F : (Fin m → ZMod p) → (Fin m → ZMod p) → (Fin m → ZMod p) → ℝ) :
    cyclicConfigurationAverage m F =
      𝔼 s : Fin m → ZMod p, 𝔼 r : Fin m → ZMod p, 𝔼 h : Fin m → ZMod p, F r (s-r) h := by
  classical
  let K := ZMod p
  let T := Fin m → K
  let O := Fin m → K × (K×K)
  let e : O ≃ T × (T × T) :=
    { toFun := fun z => (fun j => (z j).2.2,(fun j => (z j).2.1,fun j => (z j).1))
      invFun := fun u j => (u.2.2 j,(u.2.1 j,u.1 j))
      left_inv := by intro z; rfl
      right_inv := by intro u; rfl }
  let weight (u : T×(T×T)) := F u.2.1 (u.1-u.2.1) u.2.2
  rw [cyclic_configuration_flat]
  change (𝔼 z : O, weight (e z))=_
  calc
    _ = 𝔼 u : T×(T×T), weight u := Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := tuple_mean_three weight

end E138Regularity.Higher
