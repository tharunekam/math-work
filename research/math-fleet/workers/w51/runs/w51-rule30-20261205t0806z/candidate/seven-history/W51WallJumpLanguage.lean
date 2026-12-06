import W51WallTwoPhaseJump

/-! Every prescribed finite list of surviving accelerated blocks, with
either reference in each block and arbitrary future observations, has
an actual finite initial integer. When the supplied suffix is fixed,
exactly one integer below the full temporal binary precision realizes
it. A forbidden finite sequence of block types cannot by itself prove
the infinite mortality statement. -/
namespace W51.WallJumpLanguage

open W51.ForcedHalf W51.ForcedPrefixes W51.ForcedPacked W51.WallTwoPhaseValuation W51.WallTwoPhaseJump

abbrev Block := Nat × Bool
def shape (choice : Bool) (t : Nat) := if choice then !alternating t else true
def fit (n : Nat) (b : Block) := n.testBit 1=b.2 ∧ Live n ∧ depth n=b.1
def observe (n : Nat) (f : Nat → Bool) (k : Nat) := ∀ t, t<k → signal n t=f t

def pattern (bs : List Block) (tail : Nat → Bool) (t : Nat) : Bool :=
  match bs with
  | [] => tail t
  | b::rest =>
    if t<b.1 then shape b.2 t
    else if t=b.1 then !shape b.2 t
    else pattern rest tail (t-(b.1+1))

def width : List Block → Nat
  | [] => 0
  | b::rest => b.1+1+width rest
def follows : Nat → List Block → Prop
  | _,[] => True
  | n,b::rest => fit n b ∧ follows (jump n) rest
def after : Nat → List Block → Nat
  | n,[] => n
  | n,_::rest => after (jump n) rest

private theorem first_bit (choice : Bool) : shape choice 0=true := by
  cases choice <;> rfl

private theorem infer_choice (choice : Bool) (n : Nat) (one : signal n 0=true)
    (two : signal n 1=shape choice 1) : 0<n ∧ n.testBit 1=choice := by
  have pos : 0<n := by
    by_cases z : n=0
    · subst n; exact Bool.noConfusion one
    · omega
  have rule := (W51.ForcedPacked.physical (fun _ => false) n).1 0
  change signal n 1=xor (n.testBit 1) (signal n 0 || false) at rule
  rw [one,two] at rule
  refine ⟨pos,?_⟩
  cases choice <;> cases h : n.testBit 1 <;> simp_all [shape,alternating]

private theorem not_flip (a : Bool) : a≠ !a := by cases a <;> decide
private theorem flip_of_ne {a b : Bool} (ne : a≠b) : a= !b := by
  cases a <;> cases b <;> simp_all

private theorem block_iff (b : Block) (n : Nat) (size : 3≤b.1) (odd : b.1%2=1) :
    ((∀ t, t<b.1 → signal n t=shape b.2 t) ∧ signal n b.1= !shape b.2 b.1) ↔ fit n b := by
  constructor
  · rintro ⟨good,last⟩
    have start := (good 0 (by omega)).trans (first_bit b.2)
    obtain ⟨pos,choice⟩ := infer_choice b.2 n start (good 1 (by omega))
    obtain ⟨before,stop⟩ := first_change n (depth n) pos (depth_exact n pos).1 (depth_exact n pos).2
    have same (t : Nat) : expected n t=shape b.2 t := by simp only [expected,shape,choice]
    have height : depth n=b.1 := by
      by_cases early : depth n<b.1
      · exact False.elim (stop ((good _ early).trans (same _).symm))
      · by_cases late : b.1<depth n
        · have bad := ((before _ late).trans (same _)).symm.trans last
          exact False.elim (not_flip _ bad)
        · omega
    exact ⟨choice,⟨pos,height.symm ▸ odd⟩,height⟩
  · rintro ⟨choice,live,height⟩
    obtain ⟨before,stop⟩ := first_change n (depth n) live.1 (depth_exact n live.1).1 (depth_exact n live.1).2
    rw [height] at before stop
    have same (t : Nat) : expected n t=shape b.2 t := by simp only [expected,shape,choice]
    exact ⟨fun t h => (before t h).trans (same t),
      flip_of_ne (fun eq => stop (eq.trans (same _).symm))⟩

private theorem shift_signal (n i : Nat) : signal (jump n) i=signal n (depth n+1+i) := by
  have extend (k : Nat) : rows (fun _ => false) (jump n) k=
      rows (fun _ => false) n (depth n+1+k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (tick false) ih
  exact congrArg (fun y : Nat => y.testBit 0) (extend i)

theorem itinerary_iff (bs : List Block) (tail : Nat → Bool) (k n : Nat)
    (legal : ∀ b∈bs, 3≤b.1 ∧ b.1%2=1) :
    observe n (pattern bs tail) (width bs+k) ↔ follows n bs ∧ observe (after n bs) tail k := by
  induction bs generalizing n with
  | nil => simp [observe,pattern,width,follows,after]
  | cons b rest ih =>
    let h := b.1
    have ok := legal b (by simp)
    have others (v : Block) (hv : v∈rest) := legal v (List.mem_cons_of_mem _ hv)
    have early (t : Nat) (small : t<h) : pattern (b::rest) tail t=shape b.2 t := if_pos small
    have last : pattern (b::rest) tail h= !shape b.2 h := by simp [pattern,h]
    have late (i : Nat) : pattern (b::rest) tail (h+1+i)=pattern rest tail i := by
      rw [pattern,if_neg (by dsimp only [h]; omega),if_neg (by dsimp only [h]; omega),
        show h+1+i-(b.1+1)=i by dsimp only [h]; omega]
    constructor
    · intro code
      have bound : width (b::rest)=h+1+width rest := rfl
      have initial : fit n b := (block_iff b n ok.1 ok.2).mp
        ⟨fun t ht => (code t (by rw [bound]; omega)).trans (early t ht),
         (code h (by rw [bound]; omega)).trans last⟩
      have next : observe (jump n) (pattern rest tail) (width rest+k) := by
        intro i small
        rw [shift_signal,initial.2.2]
        exact (code (h+1+i) (by rw [bound]; omega)).trans (late i)
      obtain ⟨checked,final⟩ := (ih (jump n) others).mp next
      exact ⟨⟨initial,checked⟩,final⟩
    · rintro ⟨⟨initial,checked⟩,final⟩ t valid
      have enough := (ih (jump n) others).mpr ⟨checked,final⟩
      have head := (block_iff b n ok.1 ok.2).mpr initial
      by_cases small : t<h
      · exact (head.1 t small).trans (early t small).symm
      · by_cases stop : t=h
        · subst t; exact head.2.trans last.symm
        · let i := t-(h+1)
          have offset : h+1+i=t := by dsimp only [i]; omega
          change t<h+1+width rest+k at valid
          have suffix := enough i (by omega)
          rw [shift_signal,initial.2.2] at suffix
          change signal n (h+1+i)=pattern rest tail i at suffix
          rw [←offset]
          exact suffix.trans (late i).symm

theorem unique_code (b : Nat → Bool) (L : Nat) :
    ∃ n, (n<2^L ∧ observe n b L) ∧ ∀ m, (m<2^L ∧ observe m b L) → m=n := by
  let w := fun _ : Nat => false
  let f := decode w L (fun i => b i.val)
  let n := W51.SevenHistory.pack (pad f) L 0
  have bound : n<2^L := W51.SevenHistory.packed_bound _ _ _
  have seen : observe n b L := by
    intro t ht
    have low (j : Nat) (hj : j<L) : cells w n 0 j=pad f j := by
      change n.testBit j=pad f j
      simpa only [n,Nat.zero_add] using W51.SevenHistory.packed_value (pad f) L 0 j hj
    have eq := prefix_local (W51.ForcedPacked.physical w n) (simulate_evolves w (pad f)) L low t 0 (by omega)
    have obs := congrFun (encode_decode w L (fun i => b i.val)) ⟨t,ht⟩
    exact eq.trans obs
  refine ⟨n,⟨bound,seen⟩,?_⟩
  rintro m ⟨small,agree⟩
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j<L
  · classical
    apply Classical.byContradiction
    intro ne
    obtain ⟨u,le,first⟩ := first_of_mismatch m.testBit n.testBit j ne
    have diff := (first_observation (W51.ForcedPacked.physical w m) (W51.ForcedPacked.physical w n) u 0 first).2
    apply diff
    change signal m (0+u)=signal n (0+u)
    rw [Nat.zero_add,agree u (by omega),seen u (by omega)]
  · have powers : 2^L≤2^j := Nat.pow_le_pow_of_le (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small powers),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound powers)]

theorem all_itineraries (bs : List Block) (tail : Nat → Bool) (k : Nat)
    (legal : ∀ b∈bs, 3≤b.1 ∧ b.1%2=1) :
    ∃ n, (n<2^(width bs+k) ∧ follows n bs ∧ observe (after n bs) tail k) ∧
      ∀ m, (m<2^(width bs+k) ∧ follows m bs ∧ observe (after m bs) tail k) → m=n := by
  obtain ⟨n,⟨bound,fitCode⟩,unique⟩ := unique_code (pattern bs tail) (width bs+k)
  refine ⟨n,⟨bound,(itinerary_iff bs tail k n legal).mp fitCode⟩,?_⟩
  rintro m ⟨small,conditions⟩
  exact unique m ⟨small,(itinerary_iff bs tail k m legal).mpr conditions⟩

#print axioms itinerary_iff
#print axioms unique_code
#print axioms all_itineraries
end W51.WallJumpLanguage
