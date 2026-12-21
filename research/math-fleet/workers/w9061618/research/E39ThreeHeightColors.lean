import E39IndexTwelveTags

namespace DenseSidon.MixedRadix.IndexTwelveTags

def HardRow (X Y : ℕ) : Prop :=
  24≤X ∧ 12≤Y ∧ Y+1≤IndexTwelve.labels X+IndexTwelve.labels Y ∧ 0<IndexTwelve.required X Y

instance (X Y : ℕ) : Decidable (HardRow X Y) := by unfold HardRow; infer_instance

/-- Every positive deficit is already at X≥108 and Y≥72. The ratio X/Y
lies between 4/3 and 3/2. Equality in the upper bound occurs at (108,72). -/
theorem narrow_hard_band {X Y : ℕ} (h : HardRow X Y) :
    108≤X ∧ 72≤Y ∧ 4*Y≤3*X ∧ 2*X≤3*Y := by
  obtain ⟨hx,hy,active,hard⟩ := h
  have e := IndexTwelve.deficit_exact hx hy active
  have ⟨_,far,_⟩ := IndexTwelve.critical_band hx hy active hard
  have minX : 108≤X := by omega
  have near : 7*X≤10*Y+36 := by
    unfold IndexTwelve.required IndexTwelve.labels IndexTwelve.deletions at hard
    omega
  omega

def threeColor (X : ℕ) : ℕ := (X^3).log2%3

/-- The cube ratio is at least 2 and at most 4. Its integer binary
logarithms therefore differ by exactly one or two. -/
theorem three_separate {X Y : ℕ} (h : HardRow X Y) : threeColor X≠threeColor Y := by
  obtain ⟨hx,hy,a,b⟩ := narrow_hard_band h
  have lc := Nat.pow_le_pow_left a 3
  have uc := Nat.pow_le_pow_left b 3
  have lo : 2*Y^3≤X^3 := by nlinarith [lc,Nat.zero_le (Y^3)]
  have hi : X^3≤4*Y^3 := by nlinarith [uc,Nat.zero_le (Y^3)]
  have yp : 0<Y^3 := pow_pos (by omega) _
  have xp : 0<X^3 := pow_pos (by omega) _
  have left : (Y^3).log2+1≤(X^3).log2 := (Nat.le_log2 xp.ne').mpr (calc
    _ = 2*(2^(Y^3).log2) := by rw [Nat.pow_succ,Nat.mul_comm]
    _ ≤ 2*(Y^3) := Nat.mul_le_mul_left _ (Nat.log2_self_le yp.ne')
    _ ≤ _ := lo)
  have right : (X^3).log2≤(Y^3).log2+2 := Nat.le_of_lt_succ ((Nat.log2_lt xp.ne').mpr (calc
    _ ≤ 4*Y^3 := hi
    _ < 4*2^((Y^3).log2+1) := Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
    _ = 2^((Y^3).log2+2+1) := by
      rw [show (Y^3).log2+2+1=2+((Y^3).log2+1) by omega,Nat.pow_add 2 2,show (2:ℕ)^2=4 by decide]))
  unfold threeColor
  omega

/-- Two paths with 17 and 18 steps have the same initial and final volumes. -/
private def vertex (i : ℕ) : ℕ :=
  (#[2000000,2856295,4079211,5825715,8319980,11882158,16969475,24234914,34611032,49429659,70592844,100816995,143981541,205626880,293665518,419397680,598961755,855405742,610938644,436337995,311636607,222573729,158964203,113533695,81086809,57912944,41361957,29541090,21098518,15068755,10762244,7686493,5489764,3920840,2800300 ] : Array ℕ)[i%35]!

/-- Each of the 35 edges has at least 121 actual dyadic quotient bits and
at least 497 bits of positive deficit in the abstract volume calculation. -/
private theorem witness_edges : ∀ i : Fin 35,
    let X := max (vertex i.val) (vertex (i.val+1))
    let Y := min (vertex i.val) (vertex (i.val+1))
    HardRow X Y ∧ 121≤IndexTwelve.quotientBits X Y ∧ 497≤IndexTwelve.required X Y := by decide

/-- The universal abstract positive-deficit graph cannot use only two
colors. This lower bound is on all allowed integer volume pairs. -/
theorem two_do_not_separate (c : ℕ → ℕ) (bounded : ∀ n,c n<2) :
    ∃ X Y, HardRow X Y ∧ c X=c Y := by
  by_contra! no
  let f (i : ℕ) := c (vertex i)
  have adj (i : ℕ) (hi : i<35) : f i+f (i+1)=1 := by
    have h := (witness_edges ⟨i,hi⟩).1
    change HardRow (max (vertex i) (vertex (i+1))) (min (vertex i) (vertex (i+1))) at h
    have neq : c (vertex i)≠c (vertex (i+1)) := by
      rcases le_total (vertex i) (vertex (i+1)) with le|le
      · rw [max_eq_right le,min_eq_left le] at h
        exact (no _ _ h).symm
      · rw [max_eq_left le,min_eq_right le] at h
        exact no _ _ h
    have a := bounded (vertex i)
    have b := bounded (vertex (i+1))
    unfold f
    omega
  have even (n : ℕ) (hn : n≤17) : f (2*n)=f 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have prior := ih (by omega)
      have e := adj (2*n) (by omega)
      have g := adj (2*n+1) (by omega)
      rw [show 2*(n+1)=2*n+1+1 by omega]
      omega
  have e : f 34=f 0 := even 17 (by decide)
  have endEq : f 35=f 0 := rfl
  have last := adj 34 (by decide)
  change f 34 + f 35 = 1 at last
  omega

end DenseSidon.MixedRadix.IndexTwelveTags
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.narrow_hard_band
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.three_separate
#print axioms DenseSidon.MixedRadix.IndexTwelveTags.two_do_not_separate
