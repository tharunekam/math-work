import QueueUpperAtomPrefix

noncomputable section
namespace WastlundQueueUpperAtom
open WastlundQueueUpperEnvelope WastlundQueueOccupationRow

/-- At population r+1, a hold after a row birth takes a row slot. A hold
after a death takes the globally numbered death slot. -/
def firstGate (m n k i r : ℕ) : ℝ :=
  slotAtom (alpha m n k i ((i-(r+1):ℕ):ℝ)) (rowTop n k i)
def extraGate (m n k i r : ℕ) : ℝ :=
  slotAtom (alpha m n k i ((i-(r+1):ℕ):ℝ)) (deathTop m k ((i-(r+1):ℕ):ℝ))

/-- A death that empties an intermediate row has no following hold. Its unique
death slot must be padded right away. The final death is outside the slot list. -/
def extinctGate (m k i : ℕ) : ℝ := if i < k then slotAtom 0 (deathTop m k i) else 1

def gatedDown (nu : ℕ) (first extra : ℕ → ℝ) (e : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | len+1,r => ((first r:ℂ)*e r+((r:ℂ)+1+1)*(extra r:ℂ)*
      gatedDown nu first extra e len (r+1))/rate nu 0 r

def gatedRow (n nu : ℕ) (first extra : ℕ → ℝ) (empty : ℝ) (e : ℕ → ℂ) : ℕ → ℂ
  | 0 => (empty:ℂ)*gatedDown nu first extra e n 0
  | r+1 => (nu:ℂ)*gatedDown nu first extra e (n-r) r

def gatedStages (m n k : ℕ) : ℕ → ℕ → ℂ
  | 0 => fun r => if r=0 then 1 else 0
  | i+1 => gatedRow (i+1) (m-(i+1)) (firstGate m n k (i+1))
      (extraGate m n k (i+1)) (extinctGate m k (i+1)) (gatedStages m n k i)

theorem top_gate {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (i : ℕ) (hi : i+1 ≤ k) : firstGate m n k (i+1) i = 1 := by
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hk.trans_le hm
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < (n:ℝ)-k+(i+1:ℕ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hg := row_gap (m:=(m:ℝ)) (d:=0) hk₀.ne' hs.ne' (by simpa using hm₀.ne')
  simp only [mul_zero,zero_mul,zero_div,sub_eq_zero] at hg
  change slotAtom (alpha m n k (i+1:ℕ) ((i+1-(i+1):ℕ):ℝ)) _ = 1
  rw [Nat.sub_self,Nat.cast_zero,← hg,matched_slot]

theorem gated_top {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (i : ℕ) (hi : i ≤ k) :
    gatedStages m n k i i = stages m n k 0 i i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [gatedStages,gatedRow,stages,endpoint,occupations,Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_right,show i+1-i=1 by omega,price,zero_div]
    simp only [gatedDown,descend,mul_zero,add_zero,top_gate hk hm hn i hi,Complex.ofReal_one,
      one_mul,ih (by omega)]

/-- Scalar algebra for the actual recursive enumeration of a row when all
post-death slots match their references and each birth input is already gated. -/
theorem down_as_ordinary (nu : ℕ) (first extra : ℕ → ℝ) (e f : ℕ → ℂ)
    (len r : ℕ) (hb : ∀ q, r ≤ q → q < r+len → (first q:ℂ)*e q = f q)
    (he : ∀ q, r ≤ q → q < r+len → extra q = 1) :
    gatedDown nu first extra e len r = descend nu 0 f len r := by
  induction len generalizing r with
  | zero => rfl
  | succ l ih =>
    rw [gatedDown,descend,hb r le_rfl (by omega),he r le_rfl (by omega),Complex.ofReal_one,mul_one]
    rw [ih (r+1) (by intro q h₁ h₂; exact hb q (by omega) (by omega))
      (by intro q h₁ h₂; exact he q (by omega) (by omega))]

theorem last_extra {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    {r : ℕ} (hr : r < k) : extraGate m n k k r = 1 := by
  let d := k-(r+1)
  have hd : d < k := by dsimp [d]; omega
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast hk
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hk.trans_le hn
  have hs : (n:ℝ)-k+k ≠ 0 := by simpa using hn₀.ne'
  have hm₀ : (m:ℝ)-(d:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hd.trans_le hm).ne')
  have he := death_gap (m:=(m:ℝ)) (d:=(d:ℝ)) hk₀.ne' hs hm₀
  simp only [sub_self,mul_zero,zero_mul,zero_div,sub_eq_zero] at he
  change slotAtom (alpha m n k k d) (deathTop m k d) = 1
  rw [he,matched_slot]

theorem last_kills_lower {m n k r : ℕ} (hm : k < m) (hn : k ≤ n) (hr : r+1 < k) :
    firstGate m n k k r = 0 := by
  apply early_death_last_row
  · exact_mod_cast (show 0 < k-(r+1) by omega)
  · exact_mod_cast (show k-(r+1) < k by omega)
  · exact_mod_cast hm
  · exact_mod_cast hn

end WastlundQueueUpperAtom
