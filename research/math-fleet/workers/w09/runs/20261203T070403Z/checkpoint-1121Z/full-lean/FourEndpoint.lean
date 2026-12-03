import H2Assembly

namespace MO121687.Full
open Finset MvPolynomial

noncomputable def fourList : List (Poly (Fin 4)) :=
  let a := X (0:Fin 4)
  let b := a+X 1
  let c := b+X 2
  [a,b,c,c+X 3]

/-- The finite certificate consists of 84 coefficients of a homogeneous
quartic-variable polynomial of degree six. -/
def EndpointFour : Prop :=
  Below (mixture 4 fourList) ((C (1/4:ℚ)*fourList.sum)^6)

theorem endpointFour_apply {σ : Type*} (endpoint : EndpointFour) (A : Fin 4 → Poly σ)
    (hp : ∀ i, Positive (A i)) (hchain : ∀ i j, i≤j → Below (A i) (A j)) :
    Below (mixture 4 (List.ofFn A)) ((C (1/4:ℚ)*∑ i,A i)^6) := by
  let f (i : Fin 4) := if i=0 then A 0 else if i=1 then A 1-A 0 else
    if i=2 then A 2-A 1 else A 3-A 2
  have hf (i : Fin 4) : Positive (f i) := by
    dsimp [f]
    split
    · exact hp 0
    · split
      · exact (below_iff _ _).mp (hchain 0 1 (by decide))
      · split
        · exact (below_iff _ _).mp (hchain 1 2 (by decide))
        · exact (below_iff _ _).mp (hchain 2 3 (by decide))
  have H := endpoint.subst f hf
  have hlist : fourList.map (aeval f) = List.ofFn A := by
    simp [fourList,f,List.ofFn_succ,
      show (1:Fin 4) ≠ 0 by decide,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
  rw [mixture_subst,hlist,map_pow,map_mul,aeval_C,map_list_sum,hlist,List.sum_ofFn] at H
  exact H

#print axioms endpointFour_apply
end MO121687.Full
