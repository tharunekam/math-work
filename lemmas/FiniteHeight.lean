import Mathlib.Data.Nat.Prime.Factorial

namespace WitegHeight

set_option maxRecDepth 32768

private def rank (w : ℕ) : ℕ :=
  (List.range w).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime))

private def mask : ℕ := 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032

/-- A fixed factorial suffices for trial division throughout the registered interval. -/
private def trial : ℕ := 18532718694937347965436097530510785296823609396441045793117318330092082290386068409865488609988797000768975161352971551183449189831128213401843942132763743125584936372389347993692214687901085347282697877066265401639080576328353511479745865318400000000000000000000000000000000000000

private theorem trial_eq : trial = Nat.factorial 158 := by decide +kernel

private theorem prime_iff_coprime {q : ℕ} (lo : 2626 ≤ q) (hi : q ≤ 24989) :
    q.Prime ↔ Nat.gcd q trial = 1 := by
  rw [trial_eq]
  constructor
  · intro hp
    exact hp.coprime_factorial_of_lt (by omega)
  · intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m hm hs hd
    have hsqrt : q.sqrt < 159 := Nat.sqrt_lt.mpr (by omega)
    have h : m ∣ Nat.gcd q (Nat.factorial 158) :=
      Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (by omega))
    rw [hc] at h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega

private def fastRank (w : ℕ) :=
  (List.range w).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ Nat.gcd q trial = 1))

private theorem rank_eq {w : ℕ} (hw : w ≤ 24989) : rank w = fastRank w := by
  apply List.countP_congr
  intro q hq
  simp only [decide_eq_true_eq]
  have hq' := List.mem_range.mp hq
  constructor
  · rintro ⟨hlo, hr, hp⟩
    exact ⟨hlo, hr, (prime_iff_coprime hlo (by omega)).mp hp⟩
  · rintro ⟨hlo, hr, hg⟩
    exact ⟨hlo, hr, (prime_iff_coprime hlo (by omega)).mpr hg⟩

private def segment (a b : ℕ) : ℕ :=
  ((List.range b).map (a + ·)).countP
    (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ Nat.gcd q trial = 1))

private theorem fastRank_add (a b : ℕ) :
    fastRank (a+b) = fastRank a + segment a b := by
  simp only [fastRank, segment, List.range_add, List.countP_append]

private theorem prefix0 : fastRank 1 = 0 := by decide +kernel

private theorem block0 : segment 1 512 = 0 := by decide +kernel

private theorem prefix1 : fastRank 513 = 0 := by
  change fastRank (1+512) = 0
  rw [fastRank_add, prefix0, block0]

private theorem block1 : segment 513 512 = 0 := by decide +kernel

private theorem prefix2 : fastRank 1025 = 0 := by
  change fastRank (513+512) = 0
  rw [fastRank_add, prefix1, block1]

private theorem block2 : segment 1025 512 = 0 := by decide +kernel

private theorem prefix3 : fastRank 1537 = 0 := by
  change fastRank (1025+512) = 0
  rw [fastRank_add, prefix2, block2]

private theorem block3 : segment 1537 512 = 0 := by decide +kernel

private theorem prefix4 : fastRank 2049 = 0 := by
  change fastRank (1537+512) = 0
  rw [fastRank_add, prefix3, block3]

private theorem block4 : segment 2049 512 = 0 := by decide +kernel

private theorem prefix5 : fastRank 2561 = 0 := by
  change fastRank (2049+512) = 0
  rw [fastRank_add, prefix4, block4]

private theorem block5 : segment 2561 512 = 29 := by decide +kernel

private theorem prefix6 : fastRank 3073 = 29 := by
  change fastRank (2561+512) = 29
  rw [fastRank_add, prefix5, block5]

private theorem block6 : segment 3073 512 = 30 := by decide +kernel

private theorem prefix7 : fastRank 3585 = 59 := by
  change fastRank (3073+512) = 59
  rw [fastRank_add, prefix6, block6]

private theorem block7 : segment 3585 512 = 30 := by decide +kernel

private theorem prefix8 : fastRank 4097 = 89 := by
  change fastRank (3585+512) = 89
  rw [fastRank_add, prefix7, block7]

private theorem block8 : segment 4097 512 = 30 := by decide +kernel

private theorem prefix9 : fastRank 4609 = 119 := by
  change fastRank (4097+512) = 119
  rw [fastRank_add, prefix8, block8]

private theorem block9 : segment 4609 512 = 29 := by decide +kernel

private theorem prefix10 : fastRank 5121 = 148 := by
  change fastRank (4609+512) = 148
  rw [fastRank_add, prefix9, block9]

private theorem block10 : segment 5121 512 = 26 := by decide +kernel

private theorem prefix11 : fastRank 5633 = 174 := by
  change fastRank (5121+512) = 174
  rw [fastRank_add, prefix10, block10]

private theorem block11 : segment 5633 512 = 31 := by decide +kernel

private theorem prefix12 : fastRank 6145 = 205 := by
  change fastRank (5633+512) = 205
  rw [fastRank_add, prefix11, block11]

private theorem block12 : segment 6145 512 = 30 := by decide +kernel

private theorem prefix13 : fastRank 6657 = 235 := by
  change fastRank (6145+512) = 235
  rw [fastRank_add, prefix12, block12]

private theorem block13 : segment 6657 512 = 27 := by decide +kernel

private theorem prefix14 : fastRank 7169 = 262 := by
  change fastRank (6657+512) = 262
  rw [fastRank_add, prefix13, block13]

private theorem block14 : segment 7169 512 = 32 := by decide +kernel

private theorem prefix15 : fastRank 7681 = 294 := by
  change fastRank (7169+512) = 294
  rw [fastRank_add, prefix14, block14]

private theorem block15 : segment 7681 512 = 28 := by decide +kernel

private theorem prefix16 : fastRank 8193 = 322 := by
  change fastRank (7681+512) = 322
  rw [fastRank_add, prefix15, block15]

private theorem block16 : segment 8193 512 = 31 := by decide +kernel

private theorem prefix17 : fastRank 8705 = 353 := by
  change fastRank (8193+512) = 353
  rw [fastRank_add, prefix16, block16]

private theorem block17 : segment 8705 512 = 27 := by decide +kernel

private theorem prefix18 : fastRank 9217 = 380 := by
  change fastRank (8705+512) = 380
  rw [fastRank_add, prefix17, block17]

private theorem block18 : segment 9217 512 = 29 := by decide +kernel

private theorem prefix19 : fastRank 9729 = 409 := by
  change fastRank (9217+512) = 409
  rw [fastRank_add, prefix18, block18]

private theorem block19 : segment 9729 512 = 24 := by decide +kernel

private theorem prefix20 : fastRank 10241 = 433 := by
  change fastRank (9729+512) = 433
  rw [fastRank_add, prefix19, block19]

private theorem block20 : segment 10241 512 = 26 := by decide +kernel

private theorem prefix21 : fastRank 10753 = 459 := by
  change fastRank (10241+512) = 459
  rw [fastRank_add, prefix20, block20]

private theorem block21 : segment 10753 512 = 26 := by decide +kernel

private theorem prefix22 : fastRank 11265 = 485 := by
  change fastRank (10753+512) = 485
  rw [fastRank_add, prefix21, block21]

private theorem block22 : segment 11265 512 = 22 := by decide +kernel

private theorem prefix23 : fastRank 11777 = 507 := by
  change fastRank (11265+512) = 507
  rw [fastRank_add, prefix22, block22]

private theorem block23 : segment 11777 512 = 30 := by decide +kernel

private theorem prefix24 : fastRank 12289 = 537 := by
  change fastRank (11777+512) = 537
  rw [fastRank_add, prefix23, block23]

private theorem block24 : segment 12289 512 = 31 := by decide +kernel

private theorem prefix25 : fastRank 12801 = 568 := by
  change fastRank (12289+512) = 568
  rw [fastRank_add, prefix24, block24]

private theorem block25 : segment 12801 512 = 26 := by decide +kernel

private theorem prefix26 : fastRank 13313 = 594 := by
  change fastRank (12801+512) = 594
  rw [fastRank_add, prefix25, block25]

private theorem block26 : segment 13313 512 = 28 := by decide +kernel

private theorem prefix27 : fastRank 13825 = 622 := by
  change fastRank (13313+512) = 622
  rw [fastRank_add, prefix26, block26]

private theorem block27 : segment 13825 512 = 24 := by decide +kernel

private theorem prefix28 : fastRank 14337 = 646 := by
  change fastRank (13825+512) = 646
  rw [fastRank_add, prefix27, block27]

private theorem block28 : segment 14337 512 = 28 := by decide +kernel

private theorem prefix29 : fastRank 14849 = 674 := by
  change fastRank (14337+512) = 674
  rw [fastRank_add, prefix28, block28]

private theorem block29 : segment 14849 512 = 27 := by decide +kernel

private theorem prefix30 : fastRank 15361 = 701 := by
  change fastRank (14849+512) = 701
  rw [fastRank_add, prefix29, block29]

private theorem block30 : segment 15361 512 = 25 := by decide +kernel

private theorem prefix31 : fastRank 15873 = 726 := by
  change fastRank (15361+512) = 726
  rw [fastRank_add, prefix30, block30]

private theorem block31 : segment 15873 512 = 28 := by decide +kernel

private theorem prefix32 : fastRank 16385 = 754 := by
  change fastRank (15873+512) = 754
  rw [fastRank_add, prefix31, block31]

private theorem block32 : segment 16385 512 = 21 := by decide +kernel

private theorem prefix33 : fastRank 16897 = 775 := by
  change fastRank (16385+512) = 775
  rw [fastRank_add, prefix32, block32]

private theorem block33 : segment 16897 512 = 26 := by decide +kernel

private theorem prefix34 : fastRank 17409 = 801 := by
  change fastRank (16897+512) = 801
  rw [fastRank_add, prefix33, block33]

private theorem block34 : segment 17409 512 = 23 := by decide +kernel

private theorem prefix35 : fastRank 17921 = 824 := by
  change fastRank (17409+512) = 824
  rw [fastRank_add, prefix34, block34]

private theorem block35 : segment 17921 512 = 33 := by decide +kernel

private theorem prefix36 : fastRank 18433 = 857 := by
  change fastRank (17921+512) = 857
  rw [fastRank_add, prefix35, block35]

private theorem block36 : segment 18433 512 = 23 := by decide +kernel

private theorem prefix37 : fastRank 18945 = 880 := by
  change fastRank (18433+512) = 880
  rw [fastRank_add, prefix36, block36]

private theorem block37 : segment 18945 512 = 27 := by decide +kernel

private theorem prefix38 : fastRank 19457 = 907 := by
  change fastRank (18945+512) = 907
  rw [fastRank_add, prefix37, block37]

private theorem block38 : segment 19457 512 = 28 := by decide +kernel

private theorem prefix39 : fastRank 19969 = 935 := by
  change fastRank (19457+512) = 935
  rw [fastRank_add, prefix38, block38]

private theorem block39 : segment 19969 512 = 29 := by decide +kernel

private theorem prefix40 : fastRank 20481 = 964 := by
  change fastRank (19969+512) = 964
  rw [fastRank_add, prefix39, block39]

private theorem block40 : segment 20481 512 = 21 := by decide +kernel

private theorem prefix41 : fastRank 20993 = 985 := by
  change fastRank (20481+512) = 985
  rw [fastRank_add, prefix40, block40]

private theorem block41 : segment 20993 512 = 23 := by decide +kernel

private theorem prefix42 : fastRank 21505 = 1008 := by
  change fastRank (20993+512) = 1008
  rw [fastRank_add, prefix41, block41]

private theorem block42 : segment 21505 512 = 29 := by decide +kernel

private theorem prefix43 : fastRank 22017 = 1037 := by
  change fastRank (21505+512) = 1037
  rw [fastRank_add, prefix42, block42]

private theorem block43 : segment 22017 512 = 24 := by decide +kernel

private theorem prefix44 : fastRank 22529 = 1061 := by
  change fastRank (22017+512) = 1061
  rw [fastRank_add, prefix43, block43]

private theorem block44 : segment 22529 512 = 27 := by decide +kernel

private theorem prefix45 : fastRank 23041 = 1088 := by
  change fastRank (22529+512) = 1088
  rw [fastRank_add, prefix44, block44]

private theorem reject10753 : Nat.testBit mask (fastRank 10753) = false := by
  rw [prefix21]
  decide +kernel

private theorem reject12289 : Nat.testBit mask (fastRank 12289) = false := by
  rw [prefix24]
  decide +kernel

private theorem reject17921 : Nat.testBit mask (fastRank 17921) = false := by
  rw [prefix35]
  decide +kernel

private theorem reject18433 : Nat.testBit mask (fastRank 18433) = false := by
  rw [prefix36]
  decide +kernel

private theorem reject19457 : Nat.testBit mask (fastRank 19457) = false := by
  rw [prefix38]
  decide +kernel

private theorem reject23041 : Nat.testBit mask (fastRank 23041) = false := by
  rw [prefix45]
  decide +kernel


private theorem possible512 :
    ∀ i : Fin 49, let x := 512 * i.val + 1
      2626 ≤ x → Nat.gcd x trial = 1 →
      x ∈ ([7681,10753,11777,12289,13313,15361,17921,18433,19457,23041] : List ℕ) := by
  decide +kernel

private theorem filter_candidates {w : ℕ} (f : ℕ → Bool)
    (h : w ∈ ([7681,10753,11777,12289,13313,15361,17921,18433,19457,23041] : List ℕ))
    (hf : f w = true) (b1 : f 10753 = false) (b2 : f 12289 = false)
    (b3 : f 17921 = false) (b4 : f 18433 = false) (b5 : f 19457 = false)
    (b6 : f 23041 = false) :
    w = 7681 ∨ w = 11777 ∨ w = 13313 ∨ w = 15361 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have excluded (q : ℕ) (he : w = q) (bad : f q = false) : False :=
    (by decide : true ≠ false) ((hf.symm.trans (congrArg f he)).trans bad)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · exact Or.inl h
  · exact (excluded _ h b1).elim
  · exact Or.inr (Or.inl h)
  · exact (excluded _ h b2).elim
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact (excluded _ h b3).elim
  · exact (excluded _ h b4).elim
  · exact (excluded _ h b5).elim
  · exact (excluded _ h b6).elim

private theorem classify512 {w : ℕ} (hp : w.Prime) (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (hd : 512 ∣ w - 1) (hb : Nat.testBit mask (rank w) = true) :
    w = 7681 ∨ w = 11777 ∨ w = 13313 ∨ w = 15361 := by
  obtain ⟨k, hk⟩ := hd
  have heq : w = 512 * k + 1 := by omega
  have hi' : k < 49 := by omega
  have classification := possible512 ⟨k,hi'⟩
  change 2626 ≤ 512*k+1 → Nat.gcd (512*k+1) trial = 1 → (512*k+1) ∈ _ at classification
  rw [← heq] at classification
  specialize classification lo ((prime_iff_coprime lo hi).mp hp)
  rw [rank_eq hi] at hb
  exact filter_candidates (fun q => Nat.testBit mask (fastRank q)) classification hb
    reject10753 reject12289 reject17921 reject18433 reject19457 reject23041

/-- Height and the two exceptional lists, assuming the registered bit holds. -/
theorem finiteHeight {w s : ℕ} (hp : w.Prime) (lo : 2626 ≤ w) (hi : w ≤ 24989)
    (hd : 2^(s+1) ∣ w-1)
    (hb : Nat.testBit 41052635689485834813971285855901189572338478006321352080933449704945434978069522636355609905368100562036191471001453253100706221379242085802983987080689543369098284324750464725765652269848353584891745007563673530422903720067220211671925723380881913117354216816927164818680950060727273027762785493662014245184228543245738413903755429886336282238629731702032
      ((List.range w).countP (fun q => decide (2626 ≤ q ∧ q % 4 = 1 ∧ q.Prime))) = true) :
    s ≤ 9 ∧ (8 ≤ s → w ∈ ([7681,11777,13313,15361] : List ℕ)) ∧
      (9 ≤ s → w = 13313 ∨ w = 15361) := by
  by_cases h8 : 8 ≤ s
  · have d512 : 512 ∣ w-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 9 ≤ s+1 by omega)) hd
    have h := classify512 hp lo hi d512 hb
    have bad (h10 : 10 ≤ s) : False := by
      have d2048 : 2048 ∣ w-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 11 ≤ s+1 by omega)) hd
      rcases h with h|h|h|h <;> subst w <;> revert d2048 <;> decide +kernel
    have hs9 : s ≤ 9 := Nat.le_of_not_gt bad
    refine ⟨hs9, fun _ => ?_, fun h9 => ?_⟩
    · simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
    · have d1024 : 1024 ∣ w-1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 10 ≤ s+1 by omega)) hd
      rcases h with h|h|h|h
      · subst w
        exact False.elim ((by decide : ¬1024 ∣ 7681-1) d1024)
      · subst w
        exact False.elim ((by decide : ¬1024 ∣ 11777-1) d1024)
      · exact Or.inl h
      · exact Or.inr h
  · exact ⟨by omega, fun hs => (h8 hs).elim, fun hs => (h8 (by omega)).elim⟩

end WitegHeight

#print axioms WitegHeight.finiteHeight
