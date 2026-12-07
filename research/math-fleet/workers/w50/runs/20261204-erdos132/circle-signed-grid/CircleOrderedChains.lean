import CircleSignedGrid
namespace Erdos132.CircleSignedGrid
open Finset
open scoped Classical

private theorem telescope (g : ℕ) (f : ℕ→ℕ) (increasing : ∀i<g,f i≤f (i+1)) :
    (∑i∈range g,(f (i+1)-f i))+f 0=f g := by
  induction g with
  | zero => simp
  | succ g ih =>
    have old := ih (fun i hi => increasing i (by omega))
    have last := increasing g (by omega)
    rw [sum_range_succ]
    omega

def codeAt {τ : Type*} (points : τ→ℕ→ℕ×ℕ) (e : τ×ℕ) : EdgeCode :=
  (points e.1 e.2,((points e.1 (e.2+1)).1-(points e.1 e.2).1,
    (points e.1 (e.2+1)).2-(points e.1 e.2).2))

theorem ordered_chains {τ : Type*} (T : Finset τ) (g M : ℕ) (points : τ→ℕ→ℕ×ℕ)
    (inside : ∀t∈T,∀i≤g,(points t i).1<M ∧ (points t i).2<M)
    (strict : ∀t∈T,∀i<g,(points t i).1<(points t (i+1)).1 ∧
      (points t i).2<(points t (i+1)).2)
    (twice : ∀z : EdgeCode,((T×ˢrange g).filter (fun e => codeAt points e=z)).card≤2) :
    g^3*T.card≤100*M^4 := by
  classical
  by_cases ne : T.Nonempty
  · obtain ⟨t,ht⟩ := ne
    have climb (i : ℕ) (hi : i≤g) : i≤(points t i).1 := by
      induction i with
      | zero => omega
      | succ i ih =>
        have stop : i<g := by omega
        have prev := ih (by omega)
        have step := (strict t ht i stop).1
        omega
    have grid : g≤M := (climb g le_rfl).trans ((inside t ht g le_rfl).1.le)
    apply translated_grid (T×ˢrange g) g T.card M
      (by simp [Nat.mul_comm]) grid (codeAt points)
    · rintro ⟨u,i⟩ he
      obtain ⟨hu,hi⟩ := mem_product.mp he
      exact inside u hu i (mem_range.mp hi).le
    · rintro ⟨u,i⟩ he
      obtain ⟨hu,hi⟩ := mem_product.mp he
      obtain ⟨x,y⟩ := strict u hu i (mem_range.mp hi)
      exact ⟨Nat.sub_pos_of_lt x,Nat.sub_pos_of_lt y⟩
    · rw [sum_product]
      calc
        _ ≤ ∑_u∈T,2*M := by
          apply sum_le_sum
          intro u hu
          change (∑i∈range g,((points u (i+1)).1-(points u i).1+
            ((points u (i+1)).2-(points u i).2)))≤2*M
          rw [sum_add_distrib]
          have x := telescope g (fun i => (points u i).1) (fun i hi => (strict u hu i hi).1.le)
          have y := telescope g (fun i => (points u i).2) (fun i hi => (strict u hu i hi).2.le)
          have last := inside u hu g le_rfl
          omega
        _=_ := by simp [Nat.mul_comm]
    · exact twice
  · rw [not_nonempty_iff_eq_empty.mp ne]
    simp

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.ordered_chains
