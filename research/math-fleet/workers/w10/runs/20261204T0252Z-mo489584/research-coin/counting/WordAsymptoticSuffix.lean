/- Append after the original-word growth and factorial lower-count theorems. -/
namespace OMA.CoinNormalCount489584

open OMA.S_mo_489584 OMA.CoinMaximum489584 OMA.CoinAnalytic489584
open OMA.CoinWordCount489584 OMA.CoinWordGrowth489584

theorem factorial_word_upper {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p q X L : ℕ) (hp : 0 < p)
    (hlinks : ∀ b : ℕ, (R (p*b)).card < q+1 →
      ((denomPrefix {s | p*s ∈ S} X).filter (fun a =>
        (R (p*(b+a))).card ≤ (R (p*b)).card)).card ≤ L) :
    (orderedPrefix {s | p*s ∈ S} (q+1) X).card ≤
      (q+1).factorial*(X+1)+(q+1)*L*(denomPrefix {s | p*s ∈ S} X).card^q := by
  classical
  let D := {s | p*s ∈ S}
  let W := orderedPrefix D (q+1) X
  let val := fun w : Fin (q+1) → ℕ => (R (p*∑ i, w i)).card
  let G := W.filter (fun w => val w = q+1)
  let E := W.filter (fun w => val w < q+1)
  have hcover : W ⊆ G ∪ E := by
    intro w hw
    have hS := (mem_orderedPrefix.mp hw).1
    have hrep := scaled_word_isRep (p := p) w hS rfl
    have hc : val w ≤ q+1 := by
      have hlen : (List.ofFn (fun i => p*w i) : Multiset ℕ).card = q+1 := by simp
      exact ((hR _).2 _ hrep).trans hlen.le
    by_cases he : val w = q+1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,by omega⟩)
  have hG : G.card ≤ (q+1).factorial*(X+1) := card_normal_orderedPrefix_le hu R hR p (q+1) X hp
  have hE : E.card ≤ (q+1)*L*(denomPrefix D X).card^q := by
    simpa only [Nat.succ_sub_one] using
      card_nonoptimal_orderedPrefix R hR p X (q+1) L (q+1) le_rfl hlinks
  exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hG hE))

private theorem abs_of_finite_word_counts (q A N X M L B : ℕ)
    (hlo : (q+1).factorial*X ≤ B+(q+1).factorial*(N+(A+2)*(A+M+1)^q))
    (hhi : B ≤ (q+1).factorial*(X+1)+(q+1)*L*M^q) :
    |(B:ℝ)-((q+1).factorial:ℝ)*(X:ℝ)| ≤
    ((((q+1).factorial*N+(q+1).factorial)+
      ((q+1).factorial*(A+2)+(q+1))*((A+1)+M)^q*(1+L) : ℕ):ℝ) := by
  let F := (q+1).factorial
  let c₀ := F*N+F
  let c₁ := F*(A+2)+(q+1)
  let K := ((A+1)+M)^q
  let E := c₀+c₁*K*(1+L)
  have hcF : F*(A+2) ≤ c₁ := Nat.le_add_right _ _
  have hcH : q+1 ≤ c₁ := Nat.le_add_left _ _
  have hK : M^q ≤ K := Nat.pow_le_pow_left (Nat.le_add_left _ _) q
  have hle : F*(N+(A+2)*(A+M+1)^q) ≤ E := calc
    _ = F*N+(F*(A+2))*K := by
      rw [show A+M+1=(A+1)+M by omega]
      dsimp only [K]
      ring
    _ ≤ c₀+c₁*K*(1+L) := by
      apply Nat.add_le_add (Nat.le_add_right _ _)
      have hh := Nat.mul_le_mul (Nat.mul_le_mul_right K hcF) (show 1 ≤ 1+L by omega)
      simpa only [Nat.mul_one] using hh
  have hup : F+(q+1)*L*M^q ≤ E := calc
    _ = F+(q+1)*M^q*L := by ring
    _ ≤ c₀+c₁*K*(1+L) := Nat.add_le_add (Nat.le_add_left _ _)
      (Nat.mul_le_mul (Nat.mul_le_mul hcH hK) (by omega))
  have hl : F*X ≤ B+E := hlo.trans (Nat.add_le_add_left hle B)
  have hh : B ≤ F*X+E := calc
    B ≤ F*(X+1)+(q+1)*L*M^q := hhi
    _ = F*X+(F+(q+1)*L*M^q) := by ring
    _ ≤ F*X+E := Nat.add_le_add_left hup _
  have hlr : (F:ℝ)*(X:ℝ) ≤ (B:ℝ)+(E:ℝ) := by exact_mod_cast hl
  have hhr : (B:ℝ) ≤ (F:ℝ)*(X:ℝ)+(E:ℝ) := by exact_mod_cast hh
  change |(B:ℝ)-(F:ℝ)*(X:ℝ)| ≤ (E:ℝ)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The exact factorial slope of the source's pure ordered words on all
natural prefixes, using the global original shortest-payment family. -/
theorem factorial_word_asymptotic {S : Set ℕ} (hu : UniqueSSR S)
    (hpos : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p q A N : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s)
    (htail : ∀ n ≥ N, (R (p*n)).card ≤ q+1)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < q+1) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
      |((orderedPrefix {s | p*s ∈ S} (q+1) n).card : ℝ) -
        ((q+1).factorial:ℝ)*(n:ℝ)| ≤ C+ε*(n:ℝ) := by
  let D := {s | p*s ∈ S}
  let M := fun n => (denomPrefix D n).card
  let B := fun n => ((orderedPrefix D (q+1) n).card : ℝ)
  let F := (q+1).factorial
  obtain ⟨L,CM,CL,hM,hL,hlinks⟩ := original_word_growth hu hpos R hR p q (q+2) hp le_rfl hprof
  apply affine_error_of_word_sandwich q (q+2) CM CL (A+1) 1
    (F*N+F) (F*(A+2)+(q+1)) le_rfl M L B F hM hL
  intro n
  exact abs_of_finite_word_counts q A N n (M n) (L n) (orderedPrefix D (q+1) n).card
    (factorial_word_lower hu R hR p q A N n hp hq hdiv htail)
    (factorial_word_upper hu R hR p q n (L n) hp (hlinks n))

end OMA.CoinNormalCount489584

#print axioms OMA.CoinNormalCount489584.factorial_word_upper
#print axioms OMA.CoinNormalCount489584.factorial_word_asymptotic
