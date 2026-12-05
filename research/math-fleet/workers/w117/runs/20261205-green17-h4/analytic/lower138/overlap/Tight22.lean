import PureOriginal138

/-! Under the uniform eleven-red bound, exactly twenty-two reds force six original cells blue. -/

namespace Green17Tight22
open Green17Prefix204

def BlueEdges (f : Nat → Bool) : Prop :=
  ∀ b : Nat, b=0 ∨ b=138 ∨ b=276 → ∀ i : Nat, i<2 → f (b+i)=false

theorem edges (f : Nat → Bool) (cap : count f 0 278≤22)
    (low : ∀ s : Nat, s+138≤278 → 11≤count f s 138) : BlueEdges f := by
  have h0 := low 0 (by decide)
  have h2 := low 2 (by decide)
  have h138 := low 138 (by decide)
  have h140 := low 140 (by decide)
  have a : count f 0 140=count f 0 2+count f 2 138 := count_join f 0 2 138
  have b : count f 0 278=count f 0 140+count f 140 138 := count_join f 0 140 138
  have c : count f 0 140=count f 0 138+count f 138 2 := count_join f 0 138 2
  have d : count f 0 276=count f 0 138+count f 138 138 := count_join f 0 138 138
  have e : count f 0 278=count f 0 276+count f 276 2 := count_join f 0 276 2
  intro s site i small
  have zero : count f s 2=0 := by rcases site with h|h|h <;> subst s <;> omega
  have split : 2=(i+1)+(2-(i+1)) := by omega
  rw [split,count_join] at zero
  cases bit : f (s+i)
  · rfl
  · simp only [count,bit,ite_true] at zero
    omega

theorem exact_138_halves (f : Nat → Bool) (cap : count f 0 278≤22)
    (low : ∀ s : Nat, s+138≤278 → 11≤count f s 138) :
    ∀ s : Nat, s≤2 → count f s 138=11 ∧ count f (s+138) 138=11 := by
  intro s bound
  have l := low s (by omega)
  have r := low (s+138) (by omega)
  have a := count_join f 0 s 138
  have b := count_join f 0 (s+138) 138
  have d := count_join f 0 (s+138+138) (2-s)
  rw [show s+138+138+(2-s)=278 by omega] at d
  simp only [Nat.zero_add] at a b d
  omega

theorem original_edges_of_refutation (proof : Green17PureOriginal138.Refutation)
    (r : Fin 278 → Bool) (hr : Green17Band85.RedFree r) (hb : Green17Band85.BlueFree r)
    (cap : count (Green17PureOriginal138.coloring r) 0 278≤22) :
    BlueEdges (Green17PureOriginal138.coloring r) :=
  edges _ cap (Green17PureOriginal138.eleven_from proof r hr hb)

#print axioms edges
#print axioms exact_138_halves
#print axioms original_edges_of_refutation
end Green17Tight22
