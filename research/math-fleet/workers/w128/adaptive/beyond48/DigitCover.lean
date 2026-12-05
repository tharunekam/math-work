import ShardedCover

namespace FourTermInterval.AffineCover.DigitCover

def base := 4294967296

def encode (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f start + base * encode f (start+1) n

private theorem encode_add (f g : Nat → Nat) (a n : Nat) :
    encode (fun i => f i + g i) a n = encode f a n + encode g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [encode,ih,Nat.mul_add]; omega

private theorem encode_scale (f : Nat → Nat) (a n p : Nat) :
    encode (fun i => p*f i) a n = p*encode f a n := by
  induction n generalizing a with
  | zero => simp [encode]
  | succ n ih => simp only [encode,ih,Nat.mul_add,Nat.mul_left_comm base p]

private theorem encode_zero (a n : Nat) : encode (fun _ => 0) a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [encode,ih]

def digit (z i : Nat) := (z/base^i)%base

private theorem digit_eq (f : Nat → Nat) (a n i : Nat)
    (small : ∀ j < n, f (a+j)<base) (inside : i<n) :
    digit (encode f a n) i = f (a+i) := by
  induction i generalizing a n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have h := small 0 (by omega)
      simp only [Nat.add_zero] at h ⊢
      simp [digit,encode,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := small 0 (by omega)
      simp only [Nat.add_zero] at h
      have head : (f a+base*encode f (a+1) n)/base = encode f (a+1) n := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0<base),Nat.div_eq_of_lt h,Nat.zero_add]
      have tail := ih (a+1) n (fun j hj => by
        have := small (j+1) (by omega)
        simpa [Nat.add_assoc,Nat.add_comm 1 j] using this) (by omega)
      simp only [digit,Nat.pow_succ',← Nat.div_div_eq_div_mul,encode,head] at ⊢
      simpa only [digit,show a+1+i=a+(i+1) by omega] using tail

def indicator (r : Window) (i : Nat) : Nat := if (points r).contains i then 1 else 0

/-- Row encodings are certified once, before they are reused in individual duals. -/
structure Row (n : Nat) (bank : List (Nat × Nat)) where
  row : Window
  code : Nat
  legal : admissible n bank row = true
  digits : encode (indicator row) 0 n = code

abbrev Weighted (n : Nat) (bank : List (Nat × Nat)) := List (Row n bank × Nat)

def expanded {n bank} (ws : Weighted n bank) : List Window :=
  ws.map fun (r,p) => {r.row with weight := p}

def weightSum {n bank} (ws : Weighted n bank) := (ws.map Prod.snd).sum

def codeSum {n bank} (ws : Weighted n bank) := (ws.map (fun (r,p) => p*r.code)).sum

private theorem pack_eq {n bank} (ws : Weighted n bank) :
    encode (coefficient (expanded ws)) 0 n = codeSum ws := by
  induction ws with
  | nil =>
    change encode (fun _ => 0) 0 n = 0
    exact encode_zero 0 n
  | cons w ws ih =>
    obtain ⟨r,p⟩ := w
    have point : coefficient (expanded ((r,p)::ws)) =
        fun i => p*indicator r.row i + coefficient (expanded ws) i := by
      funext i
      change (if (points r.row).contains i then p else 0) + coefficient (expanded ws) i =
        p*(if (points r.row).contains i then 1 else 0) + coefficient (expanded ws) i
      cases (points r.row).contains i <;> simp
    rw [point,encode_add,encode_scale,ih,r.digits]
    rfl

private theorem coeff_le {n bank} (ws : Weighted n bank) (i : Nat) :
    coefficient (expanded ws) i ≤ weightSum ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    obtain ⟨r,p⟩ := w
    change (if (points r.row).contains i then p else 0) + coefficient (expanded ws) i ≤ p + weightSum ws
    split <;> omega

private theorem all_legal {n bank} (ws : Weighted n bank) :
    (expanded ws).all (admissible n bank) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨⟨atom,p⟩,_,rfl⟩ := List.mem_map.mp hr
  exact atom.legal

def checkPacked {n bank} (b d z : Nat) (ws : Weighted n bank) (yes no : List Nat) :=
  decide (weightSum ws<base ∧ codeSum ws=z ∧
    cost (expanded ws) + mass (List.range' 0 n) (fun i => if no.contains i then 0 else d-digit z i) <
    d*(b+1) + mass (List.range' 0 n) (fun i => if yes.contains i then digit z i-d else 0))

private theorem mass_congr (xs : List Nat) {f g : Nat → Nat} (eq : ∀ i∈xs, f i=g i) :
    mass xs f = mass xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change f a + mass xs f = g a + mass xs g
    rw [eq a (by simp),ih (fun i hi => eq i (List.mem_cons_of_mem _ hi))]

theorem checked {n bank b d z yes no} (ws : Weighted n bank)
    (h : checkPacked b d z ws yes no = true) : ConditionalBranch bank n b yes no := by
  obtain ⟨small,same,budget⟩ := of_decide_eq_true h
  have atPoint (i : Nat) (hi : i ∈ List.range' 0 n) : digit z i = coefficient (expanded ws) i := by
    rw [← same,← pack_eq]
    simpa only [Nat.zero_add] using digit_eq (coefficient (expanded ws)) 0 n i
      (fun j _ => Nat.lt_of_le_of_lt (coeff_le ws (0+j)) small) (by simpa using hi)
  have sl : mass (List.range' 0 n) (fun i => if no.contains i then 0 else d-digit z i) =
      mass (List.range' 0 n) (slack no (expanded ws) d) := by
    apply mass_congr
    intro i hi
    simp only [slack,atPoint i hi]
  have bo : mass (List.range' 0 n) (fun i => if yes.contains i then digit z i-d else 0) =
      mass (List.range' 0 n) (bonus yes (expanded ws) d) := by
    apply mass_congr
    intro i hi
    simp only [bonus,atPoint i hi]
  rw [sl,bo] at budget
  intro bs s free hy hn
  apply sound bs free (.dual d (expanded ws)) yes no hy hn
  simp only [check,all_legal,Bool.true_and,decide_eq_true_eq]
  exact budget

#print axioms checked
end FourTermInterval.AffineCover.DigitCover
