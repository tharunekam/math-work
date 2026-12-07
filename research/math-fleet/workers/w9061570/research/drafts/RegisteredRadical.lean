import RegisteredMultiplicity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace OeisA67599Research

private theorem excess_add_length_eq_sum (bs : List FactorBlock)
    (hp : ∀ b ∈ bs, 0 < b.exponent) :
    blockExcess bs + bs.length = (bs.map FactorBlock.exponent).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hfirst := hp b (by simp)
    have htail := ih (fun c hc => hp c (List.mem_cons_of_mem _ hc))
    simp only [blockExcess, List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- The canonical excess multiplicity plus the block count equals the number
of entries of the standard prime factor list, including all repetitions. -/
theorem canonical_total_is_length (n : Nat) :
    blockExcess (canonicalFactorBlocks n) + (canonicalFactorBlocks n).length =
      n.primeFactorsList.length := by
  rw [excess_add_length_eq_sum _ (fun _ hb => (canonical_block_conditions hb).2.1)]
  let l := n.primeFactorsList
  have hsets : l.dedup.toFinset = l.toFinset := by
    ext p
    simp only [List.mem_toFinset, List.mem_dedup]
  have hsum := List.sum_toFinset (fun p => l.count p) (List.nodup_dedup l)
  rw [hsets] at hsum
  calc
    ((canonicalFactorBlocks n).map FactorBlock.exponent).sum =
        (l.dedup.map (fun p => l.count p)).sum := by
          simp only [canonicalFactorBlocks, List.map_map, Function.comp_def,
            canonicalFactorBlock, l]
    _ = l.toFinset.sum (fun p => l.count p) := hsum.symm
    _ = l.length := List.sum_toFinset_count_eq_length l

/-- For an ordinary fixed point of the registered map, the length of Mathlib's
prime factor list is strictly less than eight times its number of distinct primes. -/
theorem fixed_primeFactorsList_length {n : Nat} (hn : 2 ≤ n)
    (h : OeisA67599.a n = n) :
    n.primeFactorsList.length < 8 * n.primeFactors.card := by
  have bound := registered_total_multiplicity hn h
  rw [canonical_total_is_length] at bound
  have hset : n.primeFactorsList.toFinset = n.primeFactors := by
    ext p
    simp only [List.mem_toFinset, Nat.mem_primeFactors_iff_mem_primeFactorsList]
  simpa only [canonicalFactorBlocks, List.length_map, ← List.card_toFinset,
    hset] using bound

private def exponentPlace (a : Nat) := 10 ^ ((Nat.digits 10 a).length - 1)

private theorem nine_per_place (j : Nat) : 9*j+1 ≤ 10^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ]; omega

private theorem place_width {a : Nat} (ha : 0 < a) :
    decimalWidth a = 10 * exponentPlace a := by
  have h : 0 < (Nat.digits 10 a).length := by
    by_contra! hn
    have hz : (Nat.digits 10 a).length=0 := by omega
    have low := decimal_lt_width a
    simp only [decimalWidth,hz,pow_zero] at low
    omega
  unfold decimalWidth exponentPlace
  conv_lhs => rw [show (Nat.digits 10 a).length =
    ((Nat.digits 10 a).length-1)+1 by omega, pow_succ]
  exact Nat.mul_comm _ _

private theorem place_ninth {a : Nat} (ha : 0 < a) :
    (exponentPlace a)^9 ≤ 10^(a-1) := by
  have hw := decimal_width_le (n:=a) (by omega)
  rw [place_width ha] at hw
  have hl : exponentPlace a ≤ a := by omega
  have hs := nine_per_place ((Nat.digits 10 a).length-1)
  unfold exponentPlace at hl ⊢
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

private def blockRadical : List FactorBlock → Nat
  | [] => 1
  | b :: bs => b.prime * blockRadical bs

private def placeProduct : List FactorBlock → Nat
  | [] => 1
  | b :: bs => exponentPlace b.exponent * placeProduct bs

private theorem places_le (bs : List FactorBlock) (h : ∀ b ∈ bs, 0 < b.exponent) :
    (placeProduct bs)^9 ≤ 10^(blockExcess bs) := by
  induction bs with
  | nil => simp [placeProduct,blockExcess]
  | cons b bs ih =>
    have hp := place_ninth (h b (by simp))
    have ht := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    simpa only [placeProduct,blockExcess,mul_pow,pow_add] using Nat.mul_le_mul hp ht

private theorem prefix_place_bound (bs : List FactorBlock) (c : Nat)
    (h : ∀ b ∈ bs, b.prime < b.primeWidth ∧ b.exponent < b.exponentWidth ∧
      b.primeWidth ≤ 10*b.prime ∧ b.exponentWidth = 10*exponentPlace b.exponent) :
    factorCode bs c+1 ≤ (c+1)*100^bs.length*blockRadical bs*placeProduct bs := by
  induction bs generalizing c with
  | nil => simp [factorCode,blockRadical,placeProduct]
  | cons b bs ih =>
    obtain ⟨hp,he,hw,hs⟩ := h b (by simp)
    let d := (c*b.primeWidth+b.prime)*b.exponentWidth+b.exponent
    have hb : d+1 ≤ (c+1)*(b.primeWidth*b.exponentWidth) :=
      final_block_width_bound b c hp he
    have width : b.primeWidth*b.exponentWidth ≤ 100*b.prime*exponentPlace b.exponent := by
      rw [hs]
      calc
        _ ≤ (10*b.prime)*(10*exponentPlace b.exponent) := Nat.mul_le_mul_right _ hw
        _ = _ := by ring
    have ht := ih d (fun u hu => h u (List.mem_cons_of_mem _ hu))
    change factorCode bs d+1 ≤ (c+1)*100^(bs.length+1)*(b.prime*blockRadical bs)*
      (exponentPlace b.exponent*placeProduct bs)
    calc
      _ ≤ (d+1)*100^bs.length*blockRadical bs*placeProduct bs := ht
      _ ≤ ((c+1)*(100*b.prime*exponentPlace b.exponent))*100^bs.length*
          blockRadical bs*placeProduct bs := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (hb.trans (Nat.mul_le_mul_left _ width))))
      _ = _ := by rw [pow_succ]; ring

private theorem canonical_radical (n : Nat) :
    blockRadical (canonicalFactorBlocks n) = n.primeFactors.prod id := by
  have aux (ps : List Nat) : blockRadical (ps.map (canonicalFactorBlock n)) = ps.prod := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simpa only [List.map_cons,blockRadical,canonicalFactorBlock,List.prod_cons]
        using congrArg (fun t => p*t) ih
  have hs : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
    ext p
    simp only [List.mem_toFinset, List.mem_dedup,
      Nat.mem_primeFactors_iff_mem_primeFactorsList]
  have hprod := List.prod_toFinset (fun p : Nat => p) (List.nodup_dedup n.primeFactorsList)
  rw [hs] at hprod
  rw [canonicalFactorBlocks,aux]
  simpa [id] using hprod.symm

/-- The radical contains all but an explicitly bounded factor of any fixed
point of the original registered encoding. No division by the radical is needed. -/
theorem fixed_radical_bound {n : Nat} (hn : 2 ≤ n) (fixed : OeisA67599.a n = n) :
    20*n < 3*600^n.primeFactors.card*n.primeFactors.prod id := by
  let xs := canonicalFactorBlocks n
  have positive (t : FactorBlock) (ht : t ∈ xs) := (canonical_block_conditions ht).2.1
  have hb := registered_total_multiplicity hn fixed
  change blockExcess xs + xs.length < 8*xs.length at hb
  have hcost := places_le xs positive
  have hs : blockExcess xs < 7*xs.length := by omega
  have hp : placeProduct xs ≤ 6^xs.length := by
    apply (Nat.pow_le_pow_iff_left (by decide : (9 : Nat) ≠ 0)).mp
    calc
      (placeProduct xs)^9 ≤ 10^blockExcess xs := hcost
      _ ≤ 10^(7*xs.length) := Nat.pow_le_pow_right (by decide) hs.le
      _ = (10^7)^xs.length := pow_mul _ _ _
      _ ≤ (6^9)^xs.length := Nat.pow_le_pow_left (by decide +kernel) _
      _ = (6^xs.length)^9 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 9]
  have hlen : xs.length=n.primeFactors.card := by
    have hset : n.primeFactorsList.toFinset=n.primeFactors := by
      ext p
      simp only [List.mem_toFinset, Nat.mem_primeFactors_iff_mem_primeFactorsList]
    simp only [xs,canonicalFactorBlocks,List.length_map,← List.card_toFinset,hset]
  have hrad : blockRadical xs=n.primeFactors.prod id := canonical_radical n
  rw [← hlen,← hrad]
  have code : factorCode xs 0=n := (registered_encoding_eq_factorCode hn).symm.trans fixed
  have nonempty : xs ≠ [] := by
    intro h
    rw [h] at code
    change 0=n at code
    omega
  have cond (b : FactorBlock) (ht : b ∈ xs) :
      b.prime < b.primeWidth ∧ b.exponent < b.exponentWidth ∧
      b.primeWidth ≤ 10*b.prime ∧ b.exponentWidth = 10*exponentPlace b.exponent := by
    obtain ⟨_,ha,h1,h2,h3,_⟩ := canonical_block_conditions ht
    have hcanon : b ∈ canonicalFactorBlocks n := ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hcanon
    exact ⟨h1,h2,h3,place_width ha⟩
  cases hx : xs with
  | nil => exact (nonempty hx).elim
  | cons b bs =>
    have hfirst : b ∈ xs := by simp [hx]
    obtain ⟨pb,_,_,he,_⟩ := canonical_block_conditions hfirst
    have hwidth := (cond b hfirst).2.2.2
    let c := b.prime*b.exponentWidth+b.exponent
    have htail := prefix_place_bound bs c (fun u hu => cond u (by simp [hx,hu]))
    rw [hx] at code hp
    have hc : factorCode bs c=n := by simpa [factorCode,c] using code
    rw [hc] at htail
    have hgain : 2*(c+1) ≤ 30*b.prime*exponentPlace b.exponent := by
      have sml := Nat.mul_le_mul_right b.exponentWidth
        (show 2*(b.prime+1) ≤ 3*b.prime by have := pb.two_le; omega)
      dsimp [c]
      rw [hwidth] at sml he ⊢
      nlinarith only [sml,he]
    have A : 20*(n+1) ≤
        3*100^(bs.length+1)*blockRadical (b::bs)*placeProduct (b::bs) := by
      calc
        _ ≤ 20*((c+1)*100^bs.length*blockRadical bs*placeProduct bs) :=
          Nat.mul_le_mul_left _ htail
        _ = (2*(c+1))*(10*100^bs.length*blockRadical bs*placeProduct bs) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hgain
        _ = _ := by simp only [pow_succ,blockRadical,placeProduct]; ring
    calc
      20*n < 20*(n+1) := by omega
      _ ≤ _ := A
      _ ≤ 3*100^(bs.length+1)*blockRadical (b::bs)*6^(bs.length+1) :=
        Nat.mul_le_mul_left _ hp
      _ = _ := by
        simp only [List.length_cons,show (600 : Nat)=100*6 by decide,mul_pow]
        ring

end OeisA67599Research
