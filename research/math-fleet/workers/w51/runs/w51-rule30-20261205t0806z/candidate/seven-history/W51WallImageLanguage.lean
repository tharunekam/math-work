import W51WallReverse

/-! Decide whether a finite output word has a finite predecessor by
reading it from the far western end. A state is the set of incoming
pairs that finish white. Exactly eight subsets of the four pairs are
reachable. The ordinary inverse transducer is the one used in the
sponsor's back_fin_iff, extended here to a prescribed forcing bit. -/
namespace W51.WallImageLanguage

open W51.WallReverse W51.ForcedHalf

abbrev State := Fin 8

def mask (s : State) : Nat := [0,1,4,5,10,11,14,15].getD s.val 0

def trans (s : State) (b : Bool) : State :=
  match s.val with
  | 0 => 0
  | 1 => if b then 2 else 1
  | 2 => if b then 4 else 0
  | 3 => if b then 6 else 1
  | 4 => if b then 1 else 6
  | 5 => if b then 3 else 7
  | 6 => if b then 5 else 6
  | _ => 7

def contains (s : State) (l b : Bool) := (mask s).testBit (2*l.toNat+b.toNat)

theorem trans_spec : ∀ (s : State) (y l b : Bool),
    contains (trans s y) l b=contains s b (xor y (b || l)) := by decide +kernel

/-- Indices i through i+n-1 are read in decreasing order. The two
incoming bits are at i-1 and i. -/
def recognize (y : Nat → Bool) : Nat → Nat → State → State
  | 0,_,s => s
  | n+1,i,s => trans (recognize y n (i+1) s) (y i)

private theorem restart (y : Nat → Bool) (l b : Bool) (a k : Nat) :
    let s := recover y l b a
    recover y l b (a+k)=recover (fun i => y (a+i)) s.1 s.2 k := by
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show a+(k+1)=a+k+1 by omega,recover,ih,recover]

theorem recognizes (y : Nat → Bool) (n i : Nat) (s : State) (l b : Bool) :
    let terminal := recover (fun k => y (i+k)) l b n
    contains (recognize y n i s) l b=contains s terminal.1 terminal.2 := by
  dsimp only
  induction n generalizing i l b with
  | zero => rfl
  | succ n ih =>
    rw [recognize,trans_spec,ih]
    have rec := restart (fun k => y (i+k)) l b 1 n
    have shift : (fun k => y (i+(1+k)))=fun k => y (i+1+k) := by
      funext k
      rw [Nat.add_assoc]
    rw [shift] at rec
    change recover (fun k => y (i+k)) l b (1+n)=
      recover (fun k => y (i+1+k)) b (xor (y i) (b || l)) n at rec
    rw [show n+1=1+n by omega,rec]

private theorem base_spec : ∀ l b : Bool, contains 1 l b=true ↔ l=false ∧ b=false := by decide +kernel

/-- A finite target with zero tail accepts a prescribed forcing bit
and west boundary bit precisely when its reconstructed row is finite. -/
theorem finite_iff (y : Nat → Bool) (n : Nat) (l b : Bool)
    (tail : ∀ j, n≤j → y j=false) :
    contains (recognize y n 0 1) l b=true ↔
      ∃ K, ∀ j, K≤j → (recover y l b j).2=false := by
  have spec := recognizes y n 0 1 l b
  simp only [Nat.zero_add] at spec
  rw [spec,base_spec]
  let st := recover y l b n
  have stable (k : Nat) :
      recover y l b (n+2+k)=(st.2 || st.1,st.2 || st.1) := settles y l b n tail k
  constructor
  · rintro ⟨hl,hb⟩
    refine ⟨n+2,?_⟩
    intro j hj
    have same := stable (j-(n+2))
    rw [show n+2+(j-(n+2))=j by omega] at same
    rw [same]
    change (recover y l b n).2 || (recover y l b n).1=false
    rw [hb,hl] <;> rfl
  · rintro ⟨K,white⟩
    have v := white (n+2+K) (by omega)
    rw [stable K] at v
    change st.2 || st.1=false at v
    change st.1=false ∧ st.2=false
    exact ⟨(Bool.or_eq_false_iff.mp v).2,(Bool.or_eq_false_iff.mp v).1⟩

private theorem unxor (v g : Bool) : xor (xor v g) g=v := by
  cases v <;> cases g <;> rfl

private theorem inverse (y : Nat → Bool) (l b : Bool) :
    step l (fun j => (recover y l b j).2)=y := by
  funext j
  cases j with
  | zero => exact unxor (y 0) (b || l)
  | succ j => exact unxor (y (j+1)) ((recover y l b (j+1)).2 || (recover y l b j).2)

/-- The accepted boundary labels are precisely the actual finite
one-step preimages, including the physical gate at index zero. -/
theorem accepts_iff_image (y : Nat → Bool) (n : Nat) (l b : Bool)
    (tail : ∀ j, n≤j → y j=false) :
    contains (recognize y n 0 1) l b=true ↔
      ∃ x : Nat → Bool, x 0=b ∧ step l x=y ∧ ∃ K, ∀ j, K≤j → x j=false := by
  rw [finite_iff y n l b tail]
  constructor
  · exact fun finite => ⟨fun j => (recover y l b j).2,rfl,inverse y l b,finite⟩
  · rintro ⟨x,hb,hy,K,hK⟩
    refine ⟨K,?_⟩
    intro j hj
    have eq := recovers (simulate_evolves (fun _ => l) x) 0 j
    change (recover (step l x) l (x 0) j).2=x j at eq
    rw [hy,hb] at eq
    exact eq.trans (hK j hj)

#print axioms trans_spec
#print axioms recognizes
#print axioms finite_iff
#print axioms accepts_iff_image
end W51.WallImageLanguage
