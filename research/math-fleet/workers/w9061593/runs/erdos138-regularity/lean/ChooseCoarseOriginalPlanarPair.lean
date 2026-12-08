import StraightenManyTruePlanarInputs
import SelectPositiveOriginalBox

namespace E138Regularity.PhysicalProbeSampling
open Finset

/-- A joint horizontal/anchor prime partition selects one actual pair
of parent cells with the density of the original package. The very same
indices provide the inherited two-dimensional physical coordinates. -/
theorem choose_coarse_original_planar_pair {p K : ℕ} [Fact p.Prime]
    (q : ZMod p) (len : Fin (p/K) → ℕ)
    (bij : Function.Bijective (fun z : (b : Fin (p/K)) × Fin (len b) =>
      q*((z.1.val*K+z.2.val:ℕ):ZMod p)))
    (S : Finset ((Fin 1 → ZMod p) × ZMod p)) {δ : ℝ}
    (dense : δ*((p*p:ℕ):ℝ)≤S.card) :
    ∃ b c : Fin (p/K), ∃ marks : Finset (Fin (len b) × Fin (len c)),
      δ*((len b*len c:ℕ):ℝ)≤marks.card ∧ ∀ w,
      w ∈ marks ↔
        (originalOneCoordinate (q*((b.val*K:ℕ):ZMod p)+w.1.val • q),
          q*((c.val*K:ℕ):ZMod p)+w.2.val • q) ∈ S := by
  classical
  let B := Fin (p/K)
  let T := (b : B) × Fin (len b)
  let val := fun z : T => q*((z.1.val*K+z.2.val:ℕ):ZMod p)
  let J := B × B
  let V (z : J) := Fin (len z.1) × Fin (len z.2)
  let place (z : (j : J) × V j) :=
    (originalOneCoordinate (val ⟨z.1.1,z.2.1⟩),val ⟨z.1.2,z.2.2⟩)
  let pack : ((j : J) × V j) ≃ T × T :=
    { toFun := fun z => (⟨z.1.1,z.2.1⟩,⟨z.1.2,z.2.2⟩)
      invFun := fun z => ⟨(z.1.1,z.2.1),(z.1.2,z.2.2)⟩
      left_inv := by rintro ⟨⟨b,c⟩,j,k⟩; rfl
      right_inv := by rintro ⟨⟨b,j⟩,c,k⟩; rfl }
  let coord : ZMod p ≃ (Fin 1 → ZMod p) :=
    { toFun := originalOneCoordinate
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => funext (fun j => congrArg x (Subsingleton.elim 0 j)) }
  let e : T ≃ ZMod p := Equiv.ofBijective val bij
  have equiv : Function.Bijective place := ((pack.trans ((e.trans coord).prodCongr e)).bijective)
  obtain ⟨base,_⟩ := bij.surjective 0
  letI : Nonempty J := ⟨(base.1,base.1)⟩
  have mass : δ*(Fintype.card ((Fin 1 → ZMod p) × ZMod p):ℝ)≤S.card := by
    simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_one,ZMod.card] using dense
  obtain ⟨⟨b,c⟩,good⟩ := select_positive_original_box V place equiv S mass
  let marks := univ.filter (fun w : Fin (len b) × Fin (len c) => place ⟨(b,c),w⟩ ∈ S)
  refine ⟨b,c,marks,by simpa only [V,Fintype.card_prod,Fintype.card_fin] using good,?_⟩
  intro w
  have eval (b : B) (j : Fin (len b)) : val ⟨b,j⟩=q*((b.val*K:ℕ):ZMod p)+j.val • q := by
    dsimp only [val]
    rw [Nat.cast_add,mul_add,nsmul_eq_mul,mul_comm q (j.val:ZMod p)]
  simp only [marks,mem_filter,mem_univ,true_and,place,eval]

end E138Regularity.PhysicalProbeSampling
