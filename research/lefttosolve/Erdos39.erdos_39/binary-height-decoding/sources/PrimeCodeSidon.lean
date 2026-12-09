prelude
import ModulusBlocks

namespace DenseSidon.MixedRadix

private theorem encode_zero (base d : Nat → Nat) (n : Nat) (zero : ∀ i, d i=0) :
    encode base d n=0 := by
  induction n generalizing base d with
  | zero => rfl
  | succ n ih => rw [encode,zero,ih _ _ (fun j => zero (j+1))]; simp

theorem stable_padding (base d : Nat → Nat) (m n : Nat) (le : m≤n)
    (cut : ∀ i, m≤i → d i=0) : encode base d n=encode base d m := by
  induction m generalizing base d n with
  | zero => exact encode_zero base d n (fun i => cut i (by omega))
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [encode]
      rw [ih _ _ n (by omega) (fun i hi => cut (i+1) (by omega))]

/-- Labels encode as discrete logarithm digits over pairwise coprime growing
moduli. Their sizes are measured by 21st powers, so no real logarithms occur. -/
structure Code where
  q : Nat → Nat
  generator : Nat → Nat
  height : Nat → Nat
  digit : Nat → Nat → Nat
  allowed : Nat → Prop
  grows : ∀ j, 2^(2*j+1)<q j
  coprime : ∀ i j, j<i → Nat.Coprime (q i) (q j)
  positive_height : ∀ p, allowed p → 0<height p
  active : ∀ p, allowed p → block q (digit p) (height p)
  reads : ∀ p, allowed p → ∀ j, j<height p → p%(q j) = generator j ^ digit p j % (q j)
  size : ∀ p, allowed p → p^21 ≤ 2^(8*(height p*height p))
  unique_products : ∀ a b c d, allowed a → allowed b → allowed c → allowed d →
    a*b=c*d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

def Code.word (C : Code) (p : Nat) := encode (fun j => 4*C.q j) (C.digit p) (C.height p)

private theorem sorted_words (C : Code) (a b c d : Nat)
    (ha : C.allowed a) (hb : C.allowed b) (hc : C.allowed c) (hd : C.allowed d)
    (ba : C.height b ≤ C.height a) (dc : C.height d ≤ C.height c)
    (sum : C.word a + C.word b = C.word c + C.word d) :
    (C.word a=C.word c ∧ C.word b=C.word d) ∨
    (C.word a=C.word d ∧ C.word b=C.word c) := by
  let n := max (C.height a) (C.height c)
  have an : C.height a ≤ n := Nat.le_max_left _ _
  have cn : C.height c ≤ n := Nat.le_max_right _ _
  have pad (p : Nat) (hp : C.allowed p) (pn : C.height p ≤ n) :
      encode (fun j => 4*C.q j) (C.digit p) n = C.word p :=
    stable_padding _ _ _ _ pn (C.active p hp).2
  have e : encode (fun j => 4*C.q j) (C.digit b) n + encode (fun j => 4*C.q j) (C.digit a) n =
      encode (fun j => 4*C.q j) (C.digit d) n + encode (fun j => 4*C.q j) (C.digit c) n := by
    rw [pad b hb (Nat.le_trans ba an),pad a ha an,pad d hd (Nat.le_trans dc cn),pad c hc cn]
    omega
  have pos (j : Nat) : 0<C.q j := Nat.lt_trans (Nat.pow_pos (by decide : 0<2)) (C.grows j)
  obtain ⟨hlen,hlen'⟩ := equal_sum_lengths _ _ _ _ _ n _ _ _ _ pos ba dc an cn
    (C.active b hb) (C.active a ha) (C.active d hd) (C.active c hc) e
  rw [← encode_add,← encode_add] at e
  have dig := digits_unique _ _ _ n (fun j _ => (occupancy (C.active b hb) (C.active a ha) (pos j)).2.2)
    (fun j _ => (occupancy (C.active d hd) (C.active c hc) (pos j)).2.2) e
  let s := C.height b
  let t := C.height a
  let low := moduli C.q 0 s
  let high := moduli C.q s (t-s)
  have se : C.height d=s := hlen.symm
  have te : C.height c=t := hlen'.symm
  have order : s≤t := ba
  have low_mod : ∀ r, r∈low → (a*b)%r=(c*d)%r := by
    intro r hr
    obtain ⟨j,_,upper,rfl⟩ := index_of_member _ _ _ hr
    have js : j<s := by omega
    have digits := dig j (by omega)
    exact residue_of_digit_sum (C.reads a ha j (by omega)) (C.reads b hb j js)
      (C.reads c hc j (by omega)) (C.reads d hd j (by omega)) (by omega)
  have large_low : 2^(s*s) < low.prod := by
    simpa [low,s] using (modulus_growth C.q C.grows 0 s).2 (C.positive_height b hb)
  have dsize : d^21 ≤ 2^(8*(s*s)) := se ▸ C.size d hd
  have csize : c^21 ≤ 2^(8*(t*t)) := te ▸ C.size c hc
  have label : a=c ∨ a*b=c*d := by
    by_cases same : s=t
    · apply Or.inr
      apply same_block_product low (coprime_moduli _ C.coprime _ _) (s*s) _ _ _ _ large_low
      · have h := C.size a ha
        change a^21 ≤ 2^(8*(t*t)) at h
        rwa [←same] at h
      · exact C.size b hb
      · rwa [←same] at csize
      · exact dsize
      · exact low_mod
    · have high_mod : ∀ r, r∈high → a%r=c%r := by
        intro r hr
        obtain ⟨j,above,upper,rfl⟩ := index_of_member _ _ _ hr
        have jt : j<t := by omega
        have digits := dig j (by omega)
        have bz := (C.active b hb).2 j above
        have dz := (C.active d hd).2 j (by omega)
        have same_digit : C.digit a j = C.digit c j := by omega
        rw [C.reads a ha j jt,C.reads c hc j (by omega),same_digit]
      have lh := (modulus_growth C.q C.grows s (t-s)).2 (by omega)
      have st : s+(t-s)=t := by omega
      rw [st] at lh
      exact two_range_rigidity low high (coprime_moduli _ C.coprime _ _) (coprime_moduli _ C.coprime _ _)
        (t*t) (s*s) a b c d (Nat.mul_le_mul order order) large_low lh (C.size a ha) csize (C.size b hb) dsize
        low_mod high_mod
  rcases label with eq | prod
  · subst c
    exact Or.inl ⟨rfl,by omega⟩
  · rcases C.unique_products _ _ _ _ ha hb hc hd prod with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

/-- Any family of prime-product labels satisfying the explicit construction
conditions has pairwise distinct unordered word sums. -/
theorem Code.sidon_words (C : Code) (a b c d : Nat)
    (ha : C.allowed a) (hb : C.allowed b) (hc : C.allowed c) (hd : C.allowed d)
    (sum : C.word a + C.word b = C.word c + C.word d) :
    (C.word a=C.word c ∧ C.word b=C.word d) ∨
    (C.word a=C.word d ∧ C.word b=C.word c) := by
  by_cases ba : C.height b≤C.height a
  · by_cases dc : C.height d≤C.height c
    · exact sorted_words C a b c d ha hb hc hd ba dc sum
    · have h := sorted_words C a b d c ha hb hd hc ba (by omega) (by omega)
      exact h.elim Or.inr Or.inl
  · by_cases dc : C.height d≤C.height c
    · have h := sorted_words C b a c d hb ha hc hd (by omega) dc (by omega)
      exact h.elim (fun v => Or.inr ⟨v.2,v.1⟩) (fun v => Or.inl ⟨v.2,v.1⟩)
    · have h := sorted_words C b a d c hb ha hd hc (by omega) (by omega) (by omega)
      exact h.elim (fun v => Or.inl ⟨v.2,v.1⟩) (fun v => Or.inr ⟨v.2,v.1⟩)

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.Code.sidon_words
