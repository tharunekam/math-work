import Mathlib.Tactic

namespace A087597.TerminalDecoder

/-- Decimal places from least to most significant, starting at the given lower digit. -/
def signed (lower : Fin 10) : List (Fin 10) → ℤ
  | [] => 0
  | high :: rest => (high.val : ℤ) - lower.val + 10 * signed high rest

def unsigned (lower : Fin 10) : List (Fin 10) → ℤ
  | [] => 0
  | high :: rest => (((high.val : ℤ) - lower.val).natAbs : ℤ) + 10 * unsigned high rest

/-- Read an unsigned suffix from a signed residue and the physical lower digit.
Leading zero jumps allow the requested width to exceed the length of the word. -/
def decode : ℕ → ℤ → ℤ → ℤ
  | 0, _, _ => 0
  | width+1, lower, e =>
      let high := (lower + e) % 10
      let jump := high - lower
      (jump.natAbs : ℤ) + 10 * decode width high ((e - jump) / 10)

private theorem step (k : ℕ) (lower high tail : ℤ) (hl : 0 ≤ high) (hu : high < 10) :
    decode (k+1) lower (high-lower+10*tail) =
      ((high-lower).natAbs : ℤ) + 10 * decode k high tail := by
  have hd : (lower+(high-lower+10*tail))%10 = high := by omega
  have ht : ((high-lower+10*tail)-(high-lower))/10 = tail := by omega
  simp only [decode, hd, ht]

private theorem with_carry (k : ℕ) (lo : Fin 10) (xs : List (Fin 10)) (carry : ℤ) :
    decode k lo.val (signed lo xs + (10:ℤ)^k*carry) = unsigned lo (xs.take k) := by
  induction k generalizing lo xs carry with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil =>
      have hl : 0 ≤ (lo.val : ℤ) := by exact_mod_cast Nat.zero_le lo.val
      have hu : (lo.val : ℤ) < 10 := by exact_mod_cast lo.isLt
      have htail : decode k lo.val ((10:ℤ)^k*carry) = 0 := by
        simpa only [signed, unsigned, List.take_nil, zero_add] using ih lo [] carry
      change decode (k+1) lo.val (0+(10:ℤ)^(k+1)*carry) = 0
      have he : 0+(10:ℤ)^(k+1)*carry =
          (lo.val : ℤ)-lo.val+10*((10:ℤ)^k*carry) := by rw [pow_succ]; ring
      rw [he, step k _ _ _ hl hu, htail]
      simp
    | cons high rest =>
      have hl : 0 ≤ (high.val : ℤ) := by exact_mod_cast Nat.zero_le high.val
      have hu : (high.val : ℤ) < 10 := by exact_mod_cast high.isLt
      change decode (k+1) lo.val
        (((high.val : ℤ)-lo.val+10*signed high rest)+(10:ℤ)^(k+1)*carry) =
          (((high.val : ℤ)-lo.val).natAbs : ℤ) + 10*unsigned high (rest.take k)
      have he : ((high.val : ℤ)-lo.val+10*signed high rest)+(10:ℤ)^(k+1)*carry =
          (high.val : ℤ)-lo.val+10*(signed high rest+(10:ℤ)^k*carry) := by rw [pow_succ]; ring
      rw [he, step k _ _ _ hl hu, ih]

/-- The physical unsigned suffix can be reconstructed from the signed residue
modulo the exact decimal width. This holds at every width, including zero. -/
theorem decode_signed_residue (k : ℕ) (lo : Fin 10) (xs : List (Fin 10)) :
    decode k lo.val (signed lo xs % (10:ℤ)^k) = unsigned lo (xs.take k) := by
  have he (z q : ℤ) : z%q = z+q*(-(z/q)) := by
    calc
      z%q = (z%q + q*(z/q)) - q*(z/q) := by ring
      _ = z+q*(-(z/q)) := by rw [Int.emod_add_mul_ediv]; ring
  rw [he]
  exact with_carry k lo xs _

theorem unique_unsigned_suffix (k : ℕ) (lo : Fin 10) (xs ys : List (Fin 10))
    (h : signed lo xs % (10:ℤ)^k = signed lo ys % (10:ℤ)^k) :
    unsigned lo (xs.take k) = unsigned lo (ys.take k) := by
  rw [← decode_signed_residue k lo xs, ← decode_signed_residue k lo ys, h]

private theorem lower_abs (z : ℤ) : -(z.natAbs : ℤ) ≤ z := by
  cases z <;> simp <;> omega

private theorem lower_signed (lo : Fin 10) (xs : List (Fin 10)) :
    -unsigned lo xs ≤ signed lo xs := by
  induction xs generalizing lo with
  | nil => simp [signed, unsigned]
  | cons high rest ih =>
    have h := lower_abs ((high.val : ℤ)-lo.val)
    have ht := ih high
    simp only [signed, unsigned]
    omega

/-- Any terminal quartic root and triangular target carried by the same physical
decimal word obey the exact finite-search bound, independently of its length. -/
theorem terminal_root_bound (lo : Fin 10) (xs : List (Fin 10)) (r s : ℤ)
    (hr : r^2 + 8*((lo.val : ℤ)+10*signed lo xs) = 9)
    (hs : 2*unsigned lo xs = s*(s+1)) :
    r^2 ≤ 10*(2*s+1)^2-1 := by
  have hl : 0 ≤ (lo.val : ℤ) := by exact_mod_cast Nat.zero_le lo.val
  have hu := lower_signed lo xs
  nlinarith only [hl,hu,hr,hs]

/-- The two lowest unsigned jumps in a signed terminal group whose unstripped
constant is t. Its terminal lower digit is t modulo ten. -/
def twoTerminalJumps (t : ℤ) : ℤ :=
  decode 2 (t%10) ((t-t%10)/10)

/-- In the 8000 phase the positive odd quartic constant has form 5ρ. -/
def quarticTerminalSuffix (rho : ℤ) : ℤ :=
  twoTerminalJumps ((9-25*rho^2)/8)

private theorem one_period (lo e m : ℤ) :
    decode 1 lo (e+10*m) = decode 1 lo e := by
  have h : (lo+(e+10*m))%10=(lo+e)%10 := by omega
  simp [decode,h]

private theorem two_period (lo e m : ℤ) :
    decode 2 lo (e+100*m) = decode 2 lo e := by
  let a := (lo+e)%10
  have ha : (lo+(e+100*m))%10=a := by dsimp [a]; omega
  have ht : (e+100*m-(a-lo))/10=(e-(a-lo))/10+10*m := by omega
  change ((((lo+(e+100*m))%10-lo).natAbs : ℤ) +
      10*decode 1 ((lo+(e+100*m))%10) ((e+100*m-((lo+(e+100*m))%10-lo))/10)) =
    (((a-lo).natAbs : ℤ)+10*decode 1 a ((e-(a-lo))/10))
  rw [ha,ht,one_period]

private theorem jumps_period (t m : ℤ) :
    twoTerminalJumps (t+1000*m) = twoTerminalJumps t := by
  have hd : (t+1000*m)%10=t%10 := by omega
  have he : (t+1000*m-t%10)/10=(t-t%10)/10+100*m := by omega
  simp only [twoTerminalJumps,hd,he,two_period]

private theorem quartic_period (r m : ℤ) :
    quarticTerminalSuffix (r+160*m) = quarticTerminalSuffix r := by
  have hn : 9-25*(r+160*m)^2=(9-25*r^2)+8*(1000*(-r*m-80*m^2)) := by ring
  have hdiv (a b : ℤ) : (a+8*b)/8=a/8+b := by omega
  simp only [quarticTerminalSuffix,hn,hdiv,jumps_period]

private theorem triangle_period (s m : ℤ) :
    ((s+200*m)*(s+200*m+1)/2)%100=(s*(s+1)/2)%100 := by
  have hn : (s+200*m)*(s+200*m+1)=s*(s+1)+2*(100*(2*s*m+200*m^2+m)) := by ring
  rw [hn]
  omega

private abbrev TailClass (z : ℤ) := z=3 ∨ z=28 ∨ z=53 ∨ z=78

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem triangle_table :
    ∀ a : Fin 200, (a.val : ℤ)%5=2 →
      TailClass (((a.val : ℤ)*((a.val : ℤ)+1)/2)%100) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem quartic_table :
    ∀ a : Fin 160, (a.val : ℤ)%2=1 → TailClass (quarticTerminalSuffix a.val) →
      ((a.val : ℤ)%5=2 ∨ (a.val : ℤ)%5=3) := by decide

/-- Matching the two terminal jumps to the triangular output forces the
reduced quartic constant to be a quadratic nonresidue modulo five. -/
theorem terminal_rho_nonresidue (rho s : ℤ) (hr : rho%2=1) (hs : s%5=2)
    (word : quarticTerminalSuffix rho = (s*(s+1)/2)%100) :
    rho%5=2 ∨ rho%5=3 := by
  let a : Fin 200 := ⟨(s%200).toNat, by omega⟩
  have ha : (a.val : ℤ)=s%200 := by dsimp [a]; omega
  have hs' : s=(a.val : ℤ)+200*(s/200) := by omega
  have ht := triangle_period (a.val : ℤ) (s/200)
  rw [← hs'] at ht
  have hc : TailClass ((s*(s+1)/2)%100) := by
    rw [ht]
    exact triangle_table a (by omega)
  let b : Fin 160 := ⟨(rho%160).toNat, by omega⟩
  have hb : (b.val : ℤ)=rho%160 := by dsimp [b]; omega
  have hr' : rho=(b.val : ℤ)+160*(rho/160) := by omega
  have hp := quartic_period (b.val : ℤ) (rho/160)
  rw [← hr'] at hp
  have hh : TailClass (quarticTerminalSuffix b.val) := by
    rw [← hp,word]
    exact hc
  rcases quartic_table b (by omega) hh with h | h <;> omega

#print axioms unique_unsigned_suffix
#print axioms terminal_root_bound
#print axioms terminal_rho_nonresidue

end A087597.TerminalDecoder
