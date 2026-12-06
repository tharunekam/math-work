import W51ForcedPrefixes

/-! Numeric indexing of all width-K western initial rows satisfying
the R2 black-time law through age K−1. If the driver has r white ticks
there are exactly 2^r rows: the encoder and decoder below are inverse
between those rows and Fin (2^r). -/
namespace W51.ForcedRanks
open W51.ForcedPrefixes

def whites (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => if w k then whites w k else whites w k+1

private theorem mono (w : Nat → Bool) (a b : Nat) (le : a≤b) : whites w a≤whites w b := by
  induction b with
  | zero =>
    have zero : a=0 := by omega
    rw [zero]
  | succ b ih =>
    by_cases top : a=b+1
    · rw [top]
    · have earlier := ih (by omega)
      cases h : w b <;> simp only [whites,h,Bool.false_eq_true,if_false,if_true] <;> omega

private theorem rank_lt (w : Nat → Bool) (t K : Nat) (inside : t<K) (white : w t=false) :
    whites w t<whites w K := by
  have le := mono w (t+1) K (by omega)
  simp only [whites,white,Bool.false_eq_true,if_false] at le
  omega

private theorem locates (w : Nat → Bool) (K i : Nat) (small : i<whites w K) :
    ∃ t, t<K ∧ w t=false ∧ whites w t=i := by
  induction K with
  | zero => change i<0 at small; omega
  | succ K ih =>
    by_cases below : i<whites w K
    · obtain ⟨t,ht,hb,eq⟩ := ih below
      exact ⟨t,by omega,hb,eq⟩
    · cases h : w K with
      | true =>
        simp only [whites,h,if_true] at small
        contradiction
      | false =>
        simp only [whites,h,Bool.false_eq_true,if_false] at small
        exact ⟨K,by omega,h,by omega⟩

noncomputable def position (w : Nat → Bool) (K : Nat) (i : Fin (whites w K)) :
    {t : Fin K // w t.val=false} :=
  let h := locates w K i.val i.isLt
  ⟨⟨Classical.choose h,(Classical.choose_spec h).1⟩,(Classical.choose_spec h).2.1⟩

private theorem position_rank (w : Nat → Bool) (K : Nat) (i : Fin (whites w K)) :
    whites w (position w K i).val.val=i.val :=
  (Classical.choose_spec (locates w K i.val i.isLt)).2.2

private theorem restore (w : Nat → Bool) (K : Nat) (t : {j : Fin K // w j.val=false}) :
    position w K ⟨whites w t.val.val,rank_lt w _ _ t.val.isLt t.property⟩=t := by
  let i : Fin (whites w K) := ⟨whites w t.val.val,rank_lt w _ _ t.val.isLt t.property⟩
  let u := position w K i
  have same : whites w u.val.val=whites w t.val.val := position_rank w K i
  apply Subtype.ext
  apply Fin.ext
  change u.val.val=t.val.val
  by_cases lt : u.val.val<t.val.val
  · have strict := rank_lt w _ _ lt u.property
    omega
  · by_cases gt : t.val.val<u.val.val
    · have strict := rank_lt w _ _ gt t.property
      omega
    · omega

noncomputable def samples (w : Nat → Bool) (K : Nat) (initial : Fin K → Bool) (j : Nat) : Bool :=
  if h : j<whites w K then whiteReadings w K initial (position w K ⟨j,h⟩) else false

noncomputable def code (w : Nat → Bool) (K : Nat) (initial : Fin K → Bool) : Fin (2^(whites w K)) :=
  ⟨W51.SevenHistory.pack (samples w K initial) (whites w K) 0,
    W51.SevenHistory.packed_bound _ _ _⟩

def row (w : Nat → Bool) (K : Nat) (c : Fin (2^(whites w K))) : Fin K → Bool :=
  allowedInitial w K (fun t => c.val.testBit (whites w t.val.val))

private theorem code_bit (w : Nat → Bool) (K : Nat) (a : Fin K → Bool) (j : Nat)
    (hj : j<whites w K) :
    (code w K a).val.testBit j=whiteReadings w K a (position w K ⟨j,hj⟩) := by
  have e := W51.SevenHistory.packed_value (samples w K a) (whites w K) 0 j hj
  simpa only [code,Nat.zero_add,samples,dif_pos hj] using e

theorem row_obeys (w : Nat → Bool) (K : Nat) (c : Fin (2^(whites w K)))
    (i : Fin K) (black : w i.val=true) : encode w K (row w K c) i≠w (i.val+1) :=
  black_law w K _ i black

theorem code_row (w : Nat → Bool) (K : Nat) (c : Fin (2^(whites w K))) :
    code w K (row w K c)=c := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases low : j<whites w K
  · rw [code_bit _ _ _ _ low]
    let bits (t : {i : Fin K // w i.val=false}) := c.val.testBit (whites w t.val.val)
    have eq := congrFun (recover_white w K bits) (position w K ⟨j,low⟩)
    change whiteReadings w K (row w K c) (position w K ⟨j,low⟩)=
      c.val.testBit (whites w (position w K ⟨j,low⟩).val.val) at eq
    simpa only [position_rank] using eq
  · have power : (2:Nat)^(whites w K)≤2^j := Nat.pow_le_pow_of_le (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (code w K (row w K c)).isLt power),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le c.isLt power)]

theorem row_code (w : Nat → Bool) (K : Nat) (a : Fin K → Bool)
    (allowed : ∀ i : Fin K, w i.val=true → encode w K a i≠w (i.val+1)) :
    row w K (code w K a)=a := by
  have eq : (fun t : {i : Fin K // w i.val=false} =>
      (code w K a).val.testBit (whites w t.val.val))=whiteReadings w K a := by
    funext t
    rw [code_bit _ _ _ _ (rank_lt w _ _ t.val.isLt t.property),restore]
  change allowedInitial w K _=a
  rw [eq]
  exact recover_initial w K a allowed

/-- The stated parameter space and the legal finite initial rows have
mutually inverse maps. The two-sided inverse includes K=0. -/
theorem exact_number (w : Nat → Bool) (K : Nat) :
    (∀ c : Fin (2^(whites w K)), code w K (row w K c)=c) ∧
    (∀ a : Fin K → Bool, (∀ i : Fin K, w i.val=true → encode w K a i≠w (i.val+1)) →
      row w K (code w K a)=a) ∧
    ∀ c : Fin (2^(whites w K)), ∀ i : Fin K,
      w i.val=true → encode w K (row w K c) i≠w (i.val+1) :=
  ⟨code_row w K,row_code w K,row_obeys w K⟩

#print axioms row_obeys
#print axioms code_row
#print axioms row_code
#print axioms exact_number
end W51.ForcedRanks
