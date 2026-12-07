import RegisteredRadical

namespace OeisA67599Research.RadicalBounds

private abbrev blockRadical (bs : List FactorBlock) : Nat := (bs.map FactorBlock.prime).prod

private theorem positive_radical {bs : List FactorBlock} (h : ∀ b ∈ bs, 0 < b.prime) :
    0 < blockRadical bs := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simpa only [blockRadical,List.map_cons,List.prod_cons] using
      Nat.mul_pos (h b (by simp)) (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

private theorem floor_prefix (bs : List FactorBlock) (c : Nat)
    (hw : ∀ b ∈ bs, b.prime ≤ b.primeWidth ∧ 10 ≤ b.exponentWidth) :
    c*10^bs.length*blockRadical bs ≤ factorCode bs c := by
  induction bs generalizing c with
  | nil => simp [blockRadical,factorCode]
  | cons b bs ih =>
    obtain ⟨hp,he⟩ := hw b (by simp)
    let d := (c*b.primeWidth+b.prime)*b.exponentWidth+b.exponent
    have step : c*(10*b.prime) ≤ d := by
      have width := Nat.mul_le_mul hp he
      calc
        _ = c*(b.prime*10) := by ring
        _ ≤ c*(b.primeWidth*b.exponentWidth) := Nat.mul_le_mul_left _ width
        _ ≤ d := by dsimp [d]; nlinarith only
          [Nat.zero_le (b.prime*b.exponentWidth),Nat.zero_le b.exponent]
    calc
      _ = (c*(10*b.prime))*10^bs.length*blockRadical bs := by
        simp only [List.length_cons,blockRadical,List.map_cons,List.prod_cons,pow_succ]; ring
      _ ≤ d*10^bs.length*blockRadical bs :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ step)
      _ ≤ factorCode bs d := ih d (fun t ht => hw t (List.mem_cons_of_mem _ ht))

/-- Opposite direction for the radical: the repeated copies have product
strictly larger than ten to the number of distinct prime factors. -/
theorem fixed_radical_lower {n : Nat} (hn : 2 ≤ n) (fixed : OeisA67599.a n=n) :
    10^n.primeFactors.card * n.primeFactors.prod id < n := by
  let xs := canonicalFactorBlocks n
  have hw (b : FactorBlock) (hb : b ∈ xs) :
      b.prime ≤ b.primeWidth ∧ 10 ≤ b.exponentWidth := by
    obtain ⟨_,he,hpw,_⟩ := canonical_block_conditions hb
    have membership : b ∈ canonicalFactorBlocks n := hb
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp membership
    refine ⟨hpw.le,?_⟩
    change 10 ≤ decimalWidth _
    change 10^1 ≤ 10^(Nat.digits 10 ((canonicalFactorBlock n p).exponent)).length
    apply Nat.pow_le_pow_right (by decide)
    by_contra! hs
    have hz : (Nat.digits 10 ((canonicalFactorBlock n p).exponent)).length = 0 := by omega
    have lt := decimal_lt_width ((canonicalFactorBlock n p).exponent)
    simp only [decimalWidth,hz,pow_zero] at lt
    omega
  have hc : factorCode xs 0 = n := (registered_encoding_eq_factorCode hn).symm.trans fixed
  have hlen : xs.length = n.primeFactors.card := by
    have hset : n.primeFactorsList.toFinset = n.primeFactors := by
      ext p
      simp only [List.mem_toFinset,Nat.mem_primeFactors_iff_mem_primeFactorsList]
    simp only [xs,canonicalFactorBlocks,List.length_map,← List.card_toFinset,hset]
  have hrad : blockRadical xs = n.primeFactors.prod id := by
    have hmap : (canonicalFactorBlocks n).map FactorBlock.prime = n.primeFactorsList.dedup := by
      simp [canonicalFactorBlocks,List.map_map,Function.comp_def,canonicalFactorBlock]
    have hset : n.primeFactorsList.dedup.toFinset=n.primeFactors := by
      ext p
      simp only [List.mem_toFinset,List.mem_dedup,Nat.mem_primeFactors_iff_mem_primeFactorsList]
    have hprod := List.prod_toFinset (fun p : Nat => p) (List.nodup_dedup n.primeFactorsList)
    rw [hset] at hprod
    change ((canonicalFactorBlocks n).map FactorBlock.prime).prod = _
    rw [hmap]
    simpa [id] using hprod.symm
  rw [← hlen,← hrad]
  cases hx : xs with
  | nil =>
    rw [hx] at hc
    change 0 = n at hc
    omega
  | cons b bs =>
    have hm : b ∈ xs := by simp [hx]
    have he := (canonical_block_conditions hm).2.1
    have width := (hw b hm).2
    have lower := Nat.mul_le_mul_left b.prime width
    let c := b.prime*b.exponentWidth+b.exponent
    have first : b.prime*10 < c := by dsimp [c]; omega
    have hradpos : 0 < blockRadical bs := by
      apply positive_radical
      intro u hu
      exact (canonical_block_conditions (show u ∈ xs by simp [hx,hu])).1.pos
    have ht := floor_prefix bs c (fun u hu => hw u (by simp [hx,hu]))
    rw [hx] at hc
    have value : factorCode bs c = n := by simpa [factorCode,c] using hc
    rw [value] at ht
    calc
      _ = (b.prime*10)*(10^bs.length*blockRadical bs) := by
        simp only [List.length_cons,pow_succ,blockRadical,List.map_cons,List.prod_cons]; ring
      _ < c*(10^bs.length*blockRadical bs) :=
        Nat.mul_lt_mul_of_pos_right first (Nat.mul_pos (by positivity) hradpos)
      _ ≤ n := by simpa only [Nat.mul_assoc] using ht

/-- Two-sided bounds for the Mathlib prime radical of an original fixed point. -/
theorem fixed_radical_interval {n : Nat} (hn : 2 ≤ n) (fixed : OeisA67599.a n = n) :
    10^n.primeFactors.card * n.primeFactors.prod id < n ∧
    20*n < 3*600^n.primeFactors.card * n.primeFactors.prod id :=
  ⟨fixed_radical_lower hn fixed, fixed_radical_bound hn fixed⟩

end OeisA67599Research.RadicalBounds
