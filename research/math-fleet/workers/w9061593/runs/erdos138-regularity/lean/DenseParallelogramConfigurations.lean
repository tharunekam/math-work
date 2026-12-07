import FrequencyProductProperty

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators

private theorem average_fourth {I : Type*} [Fintype I] [Nonempty I] (g : I → ℝ) :
    (𝔼 i, g i)^4 ≤ 𝔼 i, (g i)^4 := by
  have h := pow_le_pow_left₀ (sq_nonneg (𝔼 i,g i)) (real_expect_square g) 2
  have hh := real_expect_square (fun i => (g i)^2)
  have fold (a : ℝ) : (a^2)^2=a^4 := by ring
  simpa only [fold] using h.trans hh

private theorem average_fourth_iterate {I : Type*} [Fintype I] [Nonempty I] (g : I → ℝ)
    (g0 : ∀ i, 0 ≤ g i) (n : ℕ) : (𝔼 i, g i)^(4^n) ≤ 𝔼 i, (g i)^(4^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p0 : 0 ≤ (𝔼 i,g i)^(4^n) :=
      pow_nonneg (Finset.expect_nonneg (fun i _ => g0 i)) _
    have left := pow_le_pow_left₀ p0 ih 4
    have next := average_fourth (fun i => (g i)^(4^n))
    simpa only [pow_succ 4 n,pow_mul] using left.trans next

/-- The normalized weighted parallelogram count is always at least the
fourth power of the mean, including for signed real weights. -/
theorem normalized_weighted_parallelograms {p : ℕ} [NeZero p] (w : ZMod p → ℝ) :
    (𝔼 x, w x)^4 ≤ 𝔼 d : ZMod p, 𝔼 x : ZMod p, 𝔼 y : ZMod p,
      (w x*w (x+d))*(w y*w (y+d)) := by
  classical
  let C (d : ZMod p) := 𝔼 x : ZMod p, w x*w (x+d)
  have shift (x : ZMod p) : (𝔼 d : ZMod p, w (x+d))=𝔼 d : ZMod p, w d := by
    simp only [Fintype.expect_eq_sum_div_card]
    rw [(Equiv.addLeft x).sum_comp w]
  have mean : (𝔼 d : ZMod p,C d)=(𝔼 x : ZMod p,w x)^2 := by
    dsimp only [C]
    rw [expect_comm]
    simp only [← mul_expect,shift,← expect_mul,pow_two]
  have energy := real_expect_square C
  rw [mean,show ((𝔼 x : ZMod p,w x)^2)^2=(𝔼 x : ZMod p,w x)^4 by ring] at energy
  simpa only [C,pow_two,Fintype.expect_mul_expect] using energy

/-- Each axis supplies the four points x,x+d,y,y+d. This recursively
counts full products of cyclic additive parallelograms in the given
weight; all ambient choices are made with uniform probability. -/
noncomputable def frequencyConfigurationScore {p : ℕ} [NeZero p] :
    (n : ℕ) → ((Fin n → ZMod p) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | n+1, f => 𝔼 d : ZMod p, 𝔼 x : ZMod p, 𝔼 y : ZMod p,
      frequencyConfigurationScore n (fun t => (f (Fin.cons x t)*f (Fin.cons (x+d) t))*
        (f (Fin.cons y t)*f (Fin.cons (y+d) t)))

private theorem derivative_tuple_expect {p n : ℕ} [NeZero p] (f : (Fin (n+1) → ZMod p) → ℝ) :
    (𝔼 w, f w) = 𝔼 t : Fin n → ZMod p, 𝔼 h : ZMod p, f (Fin.cons h t) := by
  classical
  calc
    _ = 𝔼 z : ZMod p × (Fin n → ZMod p), f (Fin.cons z.1 z.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n+1) => ZMod p) _ _ (fun _ => rfl)).symm
    _ = 𝔼 h : ZMod p, 𝔼 t : Fin n → ZMod p, f (Fin.cons h t) := by
      simpa only [univ_product_univ] using expect_product' (univ:Finset (ZMod p))
        (univ:Finset (Fin n → ZMod p)) (fun h t => f (Fin.cons h t))
    _ = _ := expect_comm _ _ _

/-- Any density-β domain contains at least a β^(4^n) fraction of the
complete n-axis configurations, with no assumptions of independence of
the tensor entries. -/
theorem dense_frequency_configurations {p : ℕ} [NeZero p] (n : ℕ)
    (f : (Fin n → ZMod p) → ℝ) (hf : ∀ t, 0 ≤ f t) :
    (𝔼 t, f t)^(4^n) ≤ frequencyConfigurationScore n f := by
  classical
  induction n with
  | zero =>
    have const (t : Fin 0 → ZMod p) : f t=f Fin.elim0 := congrArg f (Subsingleton.elim _ _)
    simp only [frequencyConfigurationScore,pow_zero,pow_one,const,Fintype.expect_const,le_refl]
  | succ n ih =>
    let K := ZMod p
    let T := Fin n → K
    let Ω := K × (K × K)
    let W (z : Ω) (t : T) := (f (Fin.cons z.2.1 t)*f (Fin.cons (z.2.1+z.1) t))*
      (f (Fin.cons z.2.2 t)*f (Fin.cons (z.2.2+z.1) t))
    have W0 (z : Ω) (t : T) : 0 ≤ W z t := mul_nonneg (mul_nonneg (hf _) (hf _)) (mul_nonneg (hf _) (hf _))
    have nested (F : Ω → ℝ) :
        (𝔼 z : Ω, F z) = 𝔼 d : K, 𝔼 x : K, 𝔼 y : K, F (d,(x,y)) := by
      have e2 (d : K) : (𝔼 u : K×K, F (d,u))=𝔼 x : K, 𝔼 y : K, F (d,(x,y)) := by
        simpa only [univ_product_univ] using
          expect_product' (univ:Finset K) (univ:Finset K) (fun x y => F (d,(x,y)))
      calc
        _ = 𝔼 d : K, 𝔼 u : K×K, F (d,u) := by
          simpa only [univ_product_univ] using
            expect_product' (univ:Finset K) (univ:Finset (K×K)) (fun d u => F (d,u))
        _ = _ := by simp only [e2]
    let u (t : T) := 𝔼 h : K, f (Fin.cons h t)
    have u0 (t : T) : 0 ≤ u t := Finset.expect_nonneg (fun h _ => hf _)
    have first : (𝔼 t : T,u t)^4 ≤ 𝔼 t : T, 𝔼 z : Ω, W z t := by
      refine (average_fourth u).trans (Finset.expect_le_expect (fun t _ => ?_))
      rw [nested]
      exact normalized_weighted_parallelograms (fun h : K => f (Fin.cons h t))
    have swap : (𝔼 t : T, 𝔼 z : Ω, W z t)=𝔼 z : Ω, 𝔼 t : T, W z t := expect_comm _ _ _
    rw [swap] at first
    have lift := pow_le_pow_left₀ (pow_nonneg (Finset.expect_nonneg (fun t _ => u0 t)) 4) first (4^n)
    have convex := average_fourth_iterate (fun z : Ω => 𝔼 t : T, W z t)
      (fun z => Finset.expect_nonneg (fun t _ => W0 z t)) n
    have final := Finset.expect_le_expect (s:=univ) (fun z _ => ih (W z) (W0 z))
    have all := lift.trans (convex.trans final)
    rw [nested] at all
    rw [derivative_tuple_expect f,show 4^(n+1)=4*(4^n) by rw [pow_succ,mul_comm],pow_mul]
    exact all

end E138Regularity.Higher
