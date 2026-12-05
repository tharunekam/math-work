import IndexedJoin
import IndexedTransport

namespace EricksonFamily.Indexed

inductive Realized (R : Nat → Nat → Prop) : Nat → Nat → Prop where
  | ofModel {V C : Type} [Fintype V] [Fintype C] (p : Model R V C) :
    Realized R (Fintype.card V) (Fintype.card C)

theorem of_fin {R : Nat → Nat → Prop} {n k : Nat} (h : Nonempty (Model R (Fin n) (Fin k))) :
    Realized R n k := by
  obtain ⟨p⟩ := h
  simpa only [Fintype.card_fin] using Realized.ofModel p

theorem join_realized {L R T : Nat → Nat → Prop} {n k m l : Nat}
    (closed : ∀ {i j s t}, L i j → R s t → T (i+s) (j+t+i*s))
    (a : Realized L n k) (b : Realized R m l) : Realized T (n+m) (k+l+n*m) := by
  cases a with
  | ofModel a =>
    cases b with
    | ofModel b =>
      simpa only [Fintype.card_sum,Fintype.card_prod,Nat.add_assoc] using
        Realized.ofModel (join a b closed)

theorem trivial_realized {R : Nat → Nat → Prop} (hz : R 0 0) (ho : R 1 0)
    {n : Nat} (small : n≤1) : Realized R n 0 := by
  apply of_fin
  refine ⟨{ edge := fun _ _ => none, symm := fun _ _ => rfl, palette := fun _ => ∅,
            colored := ?_, mem := ?_, full := ?_, spec := ?_ }⟩
  · intro i j h
    exact (h (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim
  · intro S z; exact Fin.elim0 z
  · ext z; exact Fin.elim0 z
  · intro S
    have sz := Finset.card_le_univ S
    simp only [Fintype.card_fin] at sz
    have dis : S.card=0 ∨ S.card=1 := by omega
    rcases dis with h | h
    · simpa only [h,Finset.card_empty] using hz
    · simpa only [h,Finset.card_empty] using ho

theorem avoid {R : Nat → Nat → Prop} {n k d b : Nat} (real : Realized R n k)
    (budget : n≤2*(k+b+1)) (nv : 0<n) (kc : 0<k) (hb : b≤1)
    (hd : 0<d) (gap : ∀ t, ¬R t d) : ¬ OMA.S_opg_exact_colorings_of_graphs.P (k+b+1) (d+b+1) := by
  cases real with
  | ofModel p => exact avoid_model p budget nv kc hb hd gap

end EricksonFamily.Indexed
