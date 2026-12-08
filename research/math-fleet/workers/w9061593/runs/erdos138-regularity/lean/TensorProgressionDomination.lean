import ProgressionDifferenceDomination

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

private theorem real_head_tail {A:Type*} [Fintype A] {n:ℕ}
    (f:(Fin (n+1)→A)→ℝ) :
    (𝔼 t:Fin (n+1)→A,f t)=𝔼 a:A,𝔼 t:Fin n→A,f (Fin.cons a t) := by
  calc
    _ = 𝔼 u:A×(Fin n→A), f (Fin.cons u.1 u.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n+1)=>A) _ _ (fun _=>rfl)).symm
    _ = _ := by
      simpa only [univ_product_univ] using Finset.expect_product univ univ
        (fun u:A×(Fin n→A)=>f (Fin.cons u.1 u.2))

/-- Coordinatewise domination of nonnegative finite distributions
tensorizes on the genuine direction tuples, with exact loss C^n. -/
theorem tensor_distribution_domination {A B X:Type*}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {C:ℝ} (c0:0≤C) (n:ℕ) :
    ∀ (s:Fin n→A→X) (v:Fin n→B→X),
    (∀ i (g:X→ℝ), (∀ x,0≤g x) →
       (𝔼 a:A,g (s i a)) ≤ C*(𝔼 b:B,g (v i b))) →
    ∀ (F:(Fin n→X)→ℝ), (∀ x,0≤F x) →
      (𝔼 t:Fin n→A,F (fun i=>s i (t i))) ≤
        C^n*(𝔼 t:Fin n→B,F (fun i=>v i (t i))) := by
  classical
  induction n with
  | zero =>
    intro s v rows F positive
    have eqA (t:Fin 0→A) : (fun i=>s i (t i))=Fin.elim0 := funext (fun i=>Fin.elim0 i)
    have eqB (t:Fin 0→B) : (fun i=>v i (t i))=Fin.elim0 := funext (fun i=>Fin.elim0 i)
    simp only [eqA,eqB,Fintype.expect_const,pow_zero,one_mul,le_refl]
  | succ n ih =>
    intro s v rows F positive
    let H (x:X):=𝔼 t:Fin n→B,F (Fin.cons x (fun i=>v i.succ (t i)))
    have hpos (x:X) : 0≤H x := Finset.expect_nonneg (fun _ _=>positive _)
    have first := rows 0 H hpos
    have push (a:A) :
        (𝔼 t:Fin n→A,F (Fin.cons (s 0 a) (fun i=>s i.succ (t i)))) ≤ C^n*H (s 0 a) :=
      ih (fun i=>s i.succ) (fun i=>v i.succ) (fun i=>rows i.succ)
        (fun z=>F (Fin.cons (s 0 a) z)) (fun z=>positive _)
    have ad (a:A) (t:Fin n→A) :
        (fun i=>s i ((Fin.cons a t : Fin (n+1) → A) i))=Fin.cons (s 0 a) (fun i=>s i.succ (t i)) := by
      funext i
      exact Fin.cases (by rfl) (fun j=>by rfl) i
    have bd (b:B) (t:Fin n→B) :
        (fun i=>v i ((Fin.cons b t : Fin (n+1) → B) i))=Fin.cons (v 0 b) (fun i=>v i.succ (t i)) := by
      funext i
      exact Fin.cases (by rfl) (fun j=>by rfl) i
    rw [real_head_tail (fun t=>F (fun i=>s i (t i))),
        real_head_tail (fun t=>F (fun i=>v i (t i)))]
    simp only [ad,bd]
    calc
      _ ≤ 𝔼 a:A,C^n*H (s 0 a) := Finset.expect_le_expect (s:=univ) (fun a _=>push a)
      _ = C^n*(𝔼 a:A,H (s 0 a)) := (Finset.mul_expect _ _ _).symm
      _ ≤ C^n*(C*(𝔼 b:B,H (v 0 b))) := mul_le_mul_of_nonneg_left first (pow_nonneg c0 _)
      _ = _ := by rw [pow_succ]; dsimp [H]; ring

/-- Finite-type form of single-interval tent domination, for the actual
cyclic progression points and the uniform law of two genuine endpoints. -/
private theorem one_endpoint_expect {p L:ℕ} [NeZero p] (hL:0<L)
    (b q:ZMod p) (F:ZMod p→ℝ) (pos:∀ x,0≤F x) :
    (𝔼 j:Fin L,F (b+q*(j.val:ZMod p))) ≤
      4*(𝔼 e:Fin (2*L)×Fin (2*L),F (b+q*((e.2.val:ZMod p)-(e.1.val:ZMod p)))) := by
  have h:=normalized_progression_domination b q L hL F pos
  unfold progressionMean progressionEndpointMean at h
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_prod,Fintype.card_fin,Fintype.sum_prod_type,
    Nat.cast_mul,Nat.cast_ofNat]
  have one {n : ℕ} (g : ℕ → ℝ) : (∑ j : Fin n,g j.val)=∑ j∈range n,g j :=
    Fin.sum_univ_eq_sum_range _ _
  have left := one (n:=L) (fun j => F (b+q*(j:ZMod p)))
  have right : (∑ a : Fin (2*L), ∑ d : Fin (2*L), F (b+q*((d.val:ZMod p)-(a.val:ZMod p))))=
      ∑ a∈range (2*L), ∑ d∈range (2*L), F (b+q*((d:ZMod p)-(a:ZMod p))) := calc
    _ = ∑ a∈range (2*L), ∑ d : Fin (2*L), F (b+q*((d.val:ZMod p)-(a:ZMod p))) := one _
    _ = _ := sum_congr rfl (fun a _ => one (fun d => F (b+q*((d:ZMod p)-(a:ZMod p)))))
  rw [left,right]
  simpa only [pow_two] using h

/-- Every coordinate of the original frequency box uses the same genuine
ordinary window and physical step. Nonnegativity is required on the full
box but no injectivity or absence of cyclic wrap is needed. -/
theorem all_direction_endpoint_domination {p:ℕ} [NeZero p] (n L:ℕ) (hL:0<L)
    (b:Fin n→ZMod p) (q:ZMod p) (F:(Fin n→ZMod p)→ℝ) (pos:∀ x,0≤F x) :
    (𝔼 t:Fin n→Fin L,F (fun i=>b i+q*((t i).val:ZMod p))) ≤
      (4:ℝ)^n*(𝔼 t:Fin n→Fin (2*L)×Fin (2*L),
        F (fun i=>b i+q*(((t i).2.val:ZMod p)-((t i).1.val:ZMod p)))) := by
  let _ : NeZero L:=⟨Nat.ne_of_gt hL⟩
  let _ : NeZero (2*L):=⟨by omega⟩
  exact tensor_distribution_domination (by norm_num : (0:ℝ)≤4) n _ _
    (fun i g nn=>one_endpoint_expect hL (b i) q g nn) F pos

end E138Regularity.Higher
