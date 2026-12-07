import W51TripleSeparation

/-! In a finite interval the excess of rises over falls of a shifted binary
signal is exactly the change of its p-bit window count. Applying this to
the 1/4 itinerary forces both directed switches on a quantitative schedule. -/
namespace W51.TripleSwitches
open W51.TripleEscape (good sample)
open W51.TripleSeparation (window shift_defect)

def mass (f : Nat → Bool) (t : Nat) : Nat → Nat
  | 0 => 0
  | l+1 => mass f t l+(f (t+l)).toNat

private theorem mass_bound (f : Nat → Bool) (t l : Nat) : mass f t l≤l := by
  induction l with
  | zero => exact Nat.le_refl _
  | succ l ih =>
    change mass f t l+(f (t+l)).toNat≤l+1
    cases f (t+l) <;> simp only [Bool.toNat] <;> omega

private theorem balance (f : Nat → Bool) (t p : Nat) :
    mass f (t+1) p+(f t).toNat=mass f t p+(f (t+p)).toNat := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change mass f (t+1) p+(f (t+1+p)).toNat+(f t).toNat=
      mass f t p+(f (t+p)).toNat+(f (t+(p+1))).toNat
    rw [show t+1+p=t+(p+1) by omega]
    omega

def rises (f : Nat → Bool) (p t : Nat) := !(f t) && f (t+p)
def falls (f : Nat → Bool) (p t : Nat) := f t && !(f (t+p))
def changes (f : Nat → Bool) (p t : Nat) := xor (f t) (f (t+p))

theorem net (f : Nat → Bool) (p t l : Nat) :
    mass (rises f p) t l+mass f t p=mass (falls f p) t l+mass f (t+l) p := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have step := balance f (t+l) p
    change mass (rises f p) t l+(rises f p (t+l)).toNat+mass f t p=
      mass (falls f p) t l+(falls f p (t+l)).toNat+mass f (t+(l+1)) p
    rw [show t+(l+1)=t+l+1 by omega]
    simp only [rises,falls]
    cases a : f (t+l) <;> cases b : f (t+l+p) <;>
      simp only [a,b,Bool.toNat] at step ⊢ <;> omega

private theorem split_changes (f : Nat → Bool) (p t l : Nat) :
    mass (changes f p) t l=mass (rises f p) t l+mass (falls f p) t l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [mass,changes,rises,falls] at ih ⊢
    cases f (t+l) <;> cases f (t+l+p) <;> simp only [Bool.toNat] <;> omega

private theorem mass_add (f : Nat → Bool) (t k l : Nat) :
    mass f t (k+l)=mass f t k+mass f (t+k) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change mass f t (k+l)+(f (t+(k+l))).toNat=
      mass f t k+(mass f (t+k) l+(f (t+k+l)).toNat)
    rw [ih,show t+(k+l)=t+k+l by omega]
    omega

private theorem positive_mass (f : Nat → Bool) (t l j : Nat) (early : j<l)
    (hit : f (t+j)=true) : 0<mass f t l := by
  induction l with
  | zero => omega
  | succ l ih =>
    change 0<mass f t l+(f (t+l)).toNat
    by_cases h : j<l
    · have enough := ih h
      omega
    · have eq : j=l := by omega
      rw [eq] at hit
      rw [hit]
      change 0<mass f t l+1
      omega

/-- The endpoint after k consecutive search windows. -/
def cut (x t p : Nat) : Nat → Nat
  | 0 => t
  | k+1 => cut x t p k+window x (cut x t p k) p

private theorem cut_ge (x t p k : Nat) : t≤cut x t p k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    change t≤cut x t p k+_
    omega

/-- A closed-form description with no subtraction convention. -/
theorem cut_formula (x t p k : Nat) :
    cut x t p k+((x.log2+2)/3+p)=2^k*(t+((x.log2+2)/3+p)) := by
  induction k with
  | zero => simp only [cut,Nat.pow_zero,Nat.one_mul]
  | succ k ih =>
    change cut x t p k+window x (cut x t p k) p+_=_
    rw [Nat.pow_succ,show 2^k*2*(t+((x.log2+2)/3+p))=
      2^k*(t+((x.log2+2)/3+p))+2^k*(t+((x.log2+2)/3+p)) by
        rw [Nat.mul_assoc,Nat.two_mul,Nat.mul_add]]
    rw [←ih]
    unfold window
    omega

def code (x t : Nat) := decide (sample x t%8=1)

private theorem digit_change (x u p j : Nat)
    (atLeft : good (sample x (u+j))=true)
    (atRight : good (sample x (u+j+p))=true)
    (different : sample x (u+j)%8≠sample x (u+j+p)%8) :
    changes (code x) p (u+j)=true := by
  have a : sample x (u+j)%8=1 ∨ sample x (u+j)%8=4 := of_decide_eq_true atLeft
  have b : sample x (u+j+p)%8=1 ∨ sample x (u+j+p)%8=4 := of_decide_eq_true atRight
  rcases a with a|a <;> rcases b with b|b <;> simp_all [changes,code]

private theorem changes_at_least (x t p k : Nat) (positive : x≠0) (hp : 0<p)
    (retain : ∀ i,t≤i → i<cut x t p k+p → good (sample x i)=true) :
    k≤mass (changes (code x) p) t (cut x t p k-t) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let u := cut x t p k
    let l := window x u p
    have lower : t≤u := cut_ge _ _ _ _
    have stop : cut x t p (k+1)=u+l := rfl
    have prev := ih (fun i lo hi => retain i lo (by rw [stop]; change i<u+p at hi; omega))
    obtain ⟨j,short,different⟩ := shift_defect x u p positive hp
    change j<l at short
    have atLeft := retain (u+j) (by omega) (by rw [stop]; omega)
    have atRight := retain (u+j+p) (by omega) (by rw [stop]; omega)
    have new := positive_mass _ u l j short (digit_change x u p j atLeft atRight different)
    rw [stop,show u+l-t=(u-t)+l by omega,mass_add,show t+(u-t)=u by omega]
    change k≤mass (changes (code x) p) t (u-t) at prev
    omega

/-- After k search windows, the finite number of rises and the finite number
of falls are each at least (k-p)/2. Every input hypothesis concerns only
the sampled residues in the stated finite interval. -/
theorem both_directions (x t p k : Nat) (positive : x≠0) (hp : 0<p)
    (retain : ∀ i,t≤i → i<cut x t p k+p → good (sample x i)=true) :
    k≤2*mass (rises (code x) p) t (cut x t p k-t)+p ∧
    k≤2*mass (falls (code x) p) t (cut x t p k-t)+p := by
  let d := cut x t p k-t
  have many := changes_at_least x t p k positive hp retain
  have diff := net (code x) p t d
  have parts := split_changes (code x) p t d
  have start := mass_bound (code x) t p
  have stop := mass_bound (code x) (t+d) p
  change k≤mass (changes (code x) p) t d at many
  change k≤2*mass (rises (code x) p) t d+p ∧ k≤2*mass (falls (code x) p) t d+p
  omega

private theorem find_true (f : Nat → Bool) (t l : Nat) (pos : 0<mass f t l) :
    ∃ j,j<l ∧ f (t+j)=true := by
  induction l with
  | zero => change 0<0 at pos; omega
  | succ l ih =>
    cases e : f (t+l) with
    | false =>
      change 0<mass f t l+(f (t+l)).toNat at pos
      rw [e] at pos
      obtain ⟨j,early,hit⟩ := ih pos
      exact ⟨j,by omega,hit⟩
    | true => exact ⟨l,by omega,e⟩

/-- In a bounded interval one must see an escaping digit, or see both
1-to-4 and 4-to-1 transitions at exactly the proposed shift p. -/
theorem escape_or_swaps (x t p : Nat) (positive : x≠0) (hp : 0<p) :
    (∃ i,t≤i ∧ i<cut x t p (p+1)+p ∧ good (sample x i)=false) ∨
    ((∃ i,t≤i ∧ i<cut x t p (p+1) ∧ sample x i%8=4 ∧ sample x (i+p)%8=1) ∧
     (∃ i,t≤i ∧ i<cut x t p (p+1) ∧ sample x i%8=1 ∧ sample x (i+p)%8=4)) := by
  classical
  by_cases escaped : ∃ i,t≤i ∧ i<cut x t p (p+1)+p ∧ good (sample x i)=false
  · exact Or.inl escaped
  right
  let C := cut x t p (p+1)
  have ge : t≤C := cut_ge _ _ _ _
  have keep (i : Nat) (past : t≤i) (early : i<C+p) : good (sample x i)=true := by
    cases h : good (sample x i) with
    | true => rfl
    | false => exact False.elim (escaped ⟨i,past,early,h⟩)
  have both := both_directions x t p (p+1) positive hp keep
  have rise : 0<mass (rises (code x) p) t (C-t) := by dsimp only [C]; omega
  have fall : 0<mass (falls (code x) p) t (C-t) := by dsimp only [C]; omega
  obtain ⟨a,ha,arise⟩ := find_true _ _ _ rise
  obtain ⟨b,hb,bfall⟩ := find_true _ _ _ fall
  have options (i : Nat) (past : t≤i) (early : i<C+p) :
      sample x i%8=1 ∨ sample x i%8=4 := of_decide_eq_true (keep i past early)
  constructor
  · refine ⟨t+a,by omega,by omega,?_⟩
    rcases options (t+a) (by omega) (by omega) with h|h <;>
      rcases options (t+a+p) (by omega) (by omega) with z|z <;>
      simp_all [rises,code]
  · refine ⟨t+b,by omega,by omega,?_⟩
    rcases options (t+b) (by omega) (by omega) with h|h <;>
      rcases options (t+b+p) (by omega) (by omega) with z|z <;>
      simp_all [falls,code]

#print axioms escape_or_swaps
#print axioms net
#print axioms cut_formula
#print axioms both_directions
end W51.TripleSwitches
