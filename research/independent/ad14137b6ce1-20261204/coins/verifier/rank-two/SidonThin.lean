import SidonAnnuli

namespace IndependentCoins489584.RankTwo
open Finset

noncomputable def below (S : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (range X).filter (fun x => x∈S)

@[simp] theorem mem_below {S : Set ℕ} {X x : ℕ} : x ∈ below S X ↔ x<X ∧ x∈S := by
  classical
  simp [below]

/-- Cauchy–Schwarz on a block of bins, with the diagonal terms removed. -/
theorem block_square (F : Finset ℕ) (L : ℕ) (K : Finset ℕ) :
    (∑ k∈K, (bucket F L k).card)^2 ≤ K.card *
      ((∑ k∈K, (bucket F L k).card) + ∑ k∈K, (bucket F L k).offDiag.card) := by
  have term (k : ℕ) : (bucket F L k).card^2 =
      (bucket F L k).card + (bucket F L k).offDiag.card := by
    rw [offDiag_card,sq]
    rcases Nat.eq_zero_or_pos (bucket F L k).card with h|h
    · simp [h]
    · have one := Nat.mul_le_mul_left (bucket F L k).card h
      omega
  calc
    _ ≤ K.card * ∑ k∈K,(bucket F L k).card^2 := sq_sum_le_card_mul_sum_sq
    _ = _ := by simp_rw [term,Finset.sum_add_distrib]

/-- An everywhere square-root-sized counting function is incompatible with
bounded difference multiplicity. All scales and estimates are integral. -/
theorem not_square_lower {S : Set ℕ} (d2 : DiffTwo S) {C : ℕ} (hC : 0<C)
    (lower : ∀ z : ℕ, 0<z → z≤(below S ((C*z)^2)).card) : False := by
  classical
  let K := 8*C
  let N := 4*K^2+1
  let Z := 3*K^3*K^N+1
  let L := Z^2
  have kpos : 0<K := by dsimp [K]; omega
  have zpos : 0<Z := by dsimp [Z]; omega
  have lpos : 0<L := pow_pos zpos _
  let F := below S ((K^N)^2*L)
  have sub : ∀ x∈F,x∈S := fun _ hx => (mem_below.mp hx).2
  let mass (n : ℕ) := ∑ k∈range n,(bucket F L k).card
  let energy (n : ℕ) := ∑ k∈range n,(bucket F L k).offDiag.card
  have mass_eq {n : ℕ} (hn : n≤(K^N)^2) : mass n=(below S (n*L)).card := by
    change (∑ k∈range n,(F.filter (fun x => x/L=k)).card)=_
    rw [sum_card_fiberwise_eq_card_filter]
    apply congrArg Finset.card
    ext x
    simp only [mem_filter,mem_range,F,mem_below,Nat.div_lt_iff_lt_mul lpos]
    have bound := Nat.mul_le_mul_right L hn
    constructor
    · rintro ⟨⟨_,mem⟩,lt⟩
      exact ⟨lt,mem⟩
    · rintro ⟨lt,mem⟩
      exact ⟨⟨by omega,mem⟩,lt⟩
  have enough (i : ℕ) (hi : i≤N) : i*L≤K^2*energy ((K^i)^2) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i≤N := by omega
      have old := ih hi'
      let b := K^i
      have bp : 0<b := pow_pos kpos _
      have bN : b≤K^N := Nat.pow_le_pow_right kpos hi'
      have kbN : K*b≤K^N := by
        simpa [b,pow_succ,Nat.mul_comm] using Nat.pow_le_pow_right kpos hi
      have bkb : b≤K*b := by simpa using Nat.mul_le_mul_right b kpos
      have ordered := Nat.pow_le_pow_left bkb 2
      let J := Ico (b^2) ((K*b)^2)
      let M := ∑ j∈J,(bucket F L j).card
      let E := ∑ j∈J,(bucket F L j).offDiag.card
      have mass_join : mass (b^2)+M=mass ((K*b)^2) := sum_range_add_sum_Ico _ ordered
      have energy_join : energy (b^2)+E=energy ((K*b)^2) := sum_range_add_sum_Ico _ ordered
      have mass0 := mass_eq (Nat.pow_le_pow_left bN 2)
      have mass1 := mass_eq (Nat.pow_le_pow_left kbN 2)
      have small (a : ℕ) (ha : 0<a) :
          (below S (a^2*L)).card≤3*(a*Z) := by
        apply bounded_size d2 (fun x hx => (mem_below.mp hx).2)
        · intro x hx
          have h := (mem_below.mp hx).1.le
          simpa [L,mul_pow] using h
        · exact Nat.mul_pos ha zpos
      have up0 := small b bp
      have up1 := small (K*b) (Nat.mul_pos kpos bp)
      have down := lower (8*(b*Z)) (by positivity)
      have equal : (C*(8*(b*Z)))^2=(K*b)^2*L := by dsimp [K,L]; ring
      rw [equal] at down
      have lo : 2*(b*Z)≤M := by omega
      have hiM : M≤3*(K*b*Z) := by omega
      have sqlo := Nat.pow_le_pow_left lo 2
      have sqhi := block_square F L J
      change M^2≤J.card*(M+E) at sqhi
      have jsize : J.card≤(K*b)^2 := by simp [J]
      have sqboth := sqlo.trans (sqhi.trans (Nat.mul_le_mul_right _ jsize))
      have fact : b^2*(4*Z^2)≤b^2*(K^2*(M+E)) := by
        calc
          _ = (2*(b*Z))^2 := by ring
          _ ≤ (K*b)^2*(M+E) := sqboth
          _ = _ := by ring
      have necessary := (Nat.le_of_mul_le_mul_left fact (pow_pos bp 2))
      have zlarge : 3*K^3*b≤Z := by
        have h := Nat.mul_le_mul_left (3*K^3) bN
        dsimp [Z]; omega
      have absorb : K^2*M≤Z^2 := calc
        _ ≤ K^2*(3*(K*b*Z)) := Nat.mul_le_mul_left _ hiM
        _ = (3*K^3*b)*Z := by ring
        _ ≤ Z*Z := Nat.mul_le_mul_right Z zlarge
        _ = _ := by ring
      have pay : L≤K^2*E := by
        rw [Nat.mul_add] at necessary
        dsimp [L]
        omega
      change (i+1)*L≤K^2*energy ((K^(i+1))^2)
      have hi_id : K^(i+1)=K*b := by simp [b,pow_succ,Nat.mul_comm]
      rw [hi_id,← energy_join,Nat.mul_add,Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add old pay
  have low := enough N le_rfl
  have up : energy ((K^N)^2)≤4*L := bin_energy d2 sub lpos _
  have impossible := low.trans (Nat.mul_le_mul_left (K^2) up)
  dsimp [N] at impossible
  nlinarith

end IndependentCoins489584.RankTwo

#print axioms IndependentCoins489584.RankTwo.not_square_lower
