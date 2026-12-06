import W51StripTemplates
import W51SparseWhiteExtremal

/-! Every eventual center period has a rotation ending at an eastern
disagreement. Its two complete preceding cycles cannot force a common
eastern observation. This uses the masked Jen obstruction, as in
Rule30PrizeKit's Rule30SparseWhitePeriods. -/
namespace W51.SparseWindows
open W51.SevenHistory W51.StripTemplates W51.SparseWhiteExtremal

def colors (f : Nat → Bool) (t : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => f t :: colors f (t+1) n

theorem colors_length (f : Nat → Bool) (t n : Nat) : (colors f t n).length=n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [colors,ih]

def whites : List Bool → Nat
  | [] => 0
  | c::cs => whites cs+(if c then 0 else 1)

theorem whites_count (f : Nat → Bool) (t n : Nat) : whites (colors f t n)=count f t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [colors,whites,count,ih]

def gaps : List Bool → Nat × List Nat
  | [] => (0,[])
  | true::cs => ((gaps cs).1+1,(gaps cs).2)
  | false::cs => (0,(gaps cs).1::(gaps cs).2)

theorem gap_word (cs : List Bool) : word (gaps cs).1 (gaps cs).2=cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | false => simpa [gaps,word,more] using congrArg (List.cons false) ih
    | true => simpa [gaps,word,List.replicate_succ] using congrArg (List.cons true) ih

theorem gap_count (cs : List Bool) : (gaps cs).2.length=whites cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [gaps,whites,ih]

theorem white_window (f : Nat → Bool) (a P : Nat) (positive : 0<P) (off : f a=false) :
    ∃ rs, colors f a P=word 0 rs ∧ rs.length=count f a P := by
  cases P with
  | zero => omega
  | succ n =>
    let cs := colors f a (n+1)
    have head : (gaps cs).1=0 := by simp [cs,colors,off,gaps]
    refine ⟨(gaps cs).2,?_,(gap_count cs).trans (whites_count f a (n+1))⟩
    have eq := (gap_word cs).symm
    rwa [head] at eq

theorem drives (s : Nat → Int → Bool) (a n : Nat) :
    follows s a (colors (fun t => s t 0) a n) := by
  induction n generalizing a with
  | zero => trivial
  | succ n ih => exact ⟨rfl,ih (a+1)⟩

theorem translate (s : Nat → Int → Bool) (T P a : Nat) (cs : List Bool)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) (late : T≤a) (drive : follows s a cs) :
    follows s (a+P) cs := by
  induction cs generalizing a with
  | nil => trivial
  | cons bit cs ih =>
    refine ⟨(clock a late).trans drive.1,?_⟩
    rw [show a+P+1=a+1+P by omega]
    exact ih (a+1) (by omega) drive.2

def Known (cs : List Bool) : Prop := ∃ b, Forces cs b

theorem forced_agreement (s : Nat → Int → Bool) (update : Evolves s) (T P a : Nat)
    (cs : List Bool) (clock : ∀ t, T≤t → s (t+P) 0=s t 0)
    (late : T≤a) (drive : follows s a cs) (known : Known cs) :
    s (a+cs.length+P) 1=s (a+cs.length) 1 := by
  obtain ⟨bit,forced⟩ := known
  have one := forced s update a drive
  have two := forced s update (a+P) (translate s T P a cs clock late drive)
  rw [show a+cs.length+P=a+P+cs.length by omega]
  exact two.trans one.symm

theorem drop_prefix (s : Nat → Int → Bool) (a : Nat) (u v : List Bool)
    (drive : follows s a (u++v)) : follows s (a+u.length) v := by
  induction u generalizing a with
  | nil => exact drive
  | cons h u ih =>
    rw [List.length_cons,show a+(u.length+1)=a+1+u.length by omega]
    exact ih (a+1) drive.2

theorem extend (u v : List Bool) (bit : Bool) (forced : Forces v bit) :
    Forces (u++v) bit := by
  intro s update a drive
  have result := forced s update (a+u.length) (drop_prefix s a u v drive)
  rw [List.length_append,←Nat.add_assoc]
  exact result

theorem prefix_known (u v : List Bool) (known : Known v) : Known (u++v) := by
  obtain ⟨bit,force⟩ := known
  exact ⟨bit,extend u v bit force⟩

theorem split_black (m n : Nat) :
    List.replicate (m+n) true=List.replicate m true++List.replicate n true := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add,List.replicate_succ,ih]

theorem longer (a b : Nat) (tail : List Nat) (bit : Bool)
    (before : a≤b) (base : Forces (word a tail) bit) : Forces (word b tail) bit := by
  have ext := extend (List.replicate (b-a) true) (word a tail) bit base
  have eq : List.replicate (b-a) true++word a tail=word b tail := by
    simp only [word,←List.append_assoc,←split_black,show b-a+a=b by omega]
  rwa [eq] at ext

abbrev cycle (rs : List Nat) : List Bool := word 0 rs

theorem uncovered_cycle (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) :
    ∃ rs, rs.length=count (fun t => s t 0) T P ∧ (cycle rs).length=P ∧
      ¬Known (cycle rs++cycle rs) := by
  obtain ⟨v,late,white,diff⟩ :=
    different_white s start update (T+P) P positive (fun t ht => clock t (by omega))
  let a := v-(P+P)
  have begins : T≤a := by dsimp only [a]; omega
  have ends : a+P+P=v := by dsimp only [a]; omega
  have off : s a 0=false := by
    calc
      s a 0 = s (a+P) 0 := (clock a begins).symm
      _ = s (a+P+P) 0 := (clock (a+P) (by omega)).symm
      _ = false := by rwa [ends]
  let f := fun t => s t 0
  obtain ⟨rs,eq,whites⟩ := white_window f a P positive off
  have atCount := count_period f T P (a-T) clock
  rw [show T+(a-T)=a by omega] at atCount
  have len : (cycle rs).length=P := by
    change (word 0 rs).length=P
    rw [←eq,colors_length]
  refine ⟨rs,whites.trans atCount,len,?_⟩
  intro known
  have first : follows s a (cycle rs) := by
    change follows s a (word 0 rs)
    rw [←eq]
    exact drives s a P
  have second := translate s T P a (cycle rs) clock begins first
  have both := concat s a (cycle rs) (cycle rs) first (by rwa [len])
  have same := forced_agreement s update T P a _ clock begins both known
  rw [List.length_append,len,←Nat.add_assoc,ends] at same
  exact diff same

#print axioms gap_word
#print axioms gap_count
#print axioms white_window
#print axioms forced_agreement
#print axioms split_black
#print axioms longer
#print axioms uncovered_cycle
end W51.SparseWindows
