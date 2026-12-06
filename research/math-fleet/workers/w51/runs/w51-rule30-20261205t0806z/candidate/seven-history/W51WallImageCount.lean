import W51WallImageLanguage

/-! The exact state count for finite one-step images on a binary
half-line tends to one quarter of all output words for either forcing
bit. The inequalities below give an explicit geometric error. -/
namespace W51.WallImageCount

open W51.WallImageLanguage

def count (f : State → Nat) : Nat → State → Nat
  | 0,s => f s
  | n+1,s => count f n (trans s false)+count f n (trans s true)

def mult (b : Bool) (s : State) :=
  (contains s b false).toNat+(contains s b true).toNat

def mass (s : State) := mult false s+mult true s
def present (b : Bool) (s : State) := if mult b s=0 then 0 else 1
def single (b : Bool) (s : State) := if mult b s=1 then 1 else 0
def unknown (s : State) := if s=0 ∨ s=7 then 0 else 1

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (fun ys => false::ys) ++ (words n).map (fun ys => true::ys)

theorem counts_words (f : State → Nat) (n : Nat) (s : State) :
    count f n s=((words n).map (fun w => f (w.foldl trans s))).sum := by
  induction n generalizing s with
  | zero => simp [count,words]
  | succ n ih =>
    simp only [count,words,List.map_append,List.sum_append,List.map_map,List.foldl_cons,Function.comp_def,ih]

private theorem reads_list (y : Nat → Bool) (w : List Bool) (i : Nat) (s : State)
    (values : ∀ j, j<w.length → y (i+j)=w.getD j false) :
    recognize y w.length i s=w.foldr (fun b q => trans q b) s := by
  induction w generalizing i with
  | nil => rfl
  | cons h w ih =>
    have head : y i=h := values 0 (by simp)
    have tail (j : Nat) (hj : j<w.length) : y (i+1+j)=w.getD j false := by
      rw [show i+1+j=i+(j+1) by omega]
      exact values (j+1) (by change j+1<w.length+1; omega)
    change trans (recognize y w.length (i+1) s) (y i)=trans _ h
    rw [head,ih (i+1) tail]

/-- The high-to-low word traversal used in the count agrees with the
physical finite-preimage recognizer on its full width. -/
theorem word_state (w : List Bool) (s : State) :
    recognize (fun j => w.reverse.getD j false) w.length 0 s=w.foldl trans s := by
  have expr := reads_list (fun j => w.reverse.getD j false) w.reverse 0 s
    (fun j _ => by rw [Nat.zero_add])
  simpa only [List.length_reverse,List.foldr_reverse] using expr

private theorem facts : ∀ s : State,
    mass (trans s false)+mass (trans s true)=2*mass s ∧
    count unknown 3 s≤6*unknown s ∧
    ∀ b : Bool,
      mult b (trans s false)+mult b (trans s true)=mass s ∧
      2*present b s=mult b s+single b s ∧ single b s≤unknown s := by decide +kernel

private theorem mono {f g : State → Nat} (p : ∀ s, f s≤g s) (n : Nat) (s : State) :
    count f n s≤count g n s := by
  induction n generalizing s with
  | zero => exact p s
  | succ n ih => exact Nat.add_le_add (ih (trans s false)) (ih (trans s true))

private theorem scale (a : Nat) (f : State → Nat) (n : Nat) (s : State) :
    count (fun v => a*f v) n s=a*count f n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [count,ih,Nat.mul_add]

private theorem split_count (f : State → Nat) (n k : Nat) (s : State) :
    count f (n+k) s=count (fun v => count f n v) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    change count f ((n+k)+1) s=_
    simp only [count,ih]

private theorem mass_count (n : Nat) (s : State) : count mass n s=2^n*mass s := by
  induction n generalizing s with
  | zero => simp [count]
  | succ n ih =>
    rw [count,ih,ih,← Nat.mul_add,(facts s).1,Nat.pow_succ,Nat.mul_assoc]

private theorem mult_count (b : Bool) (n : Nat) (s : State) :
    count (mult b) (n+1) s=2^n*mass s := by
  rw [show n+1=1+n by omega,split_count]
  have eq : (fun v => count (mult b) 1 v)=mass :=
    funext fun v => ((facts v).2.2 b).1
  rw [eq,mass_count]

private theorem identity (b : Bool) (n : Nat) (s : State) :
    2*count (present b) n s=count (mult b) n s+count (single b) n s := by
  induction n generalizing s with
  | zero => exact ((facts s).2.2 b).2.1
  | succ n ih =>
    simp only [count,Nat.mul_add,ih]
    omega

private theorem decay (m : Nat) (s : State) : count unknown (3*m) s≤6^m*unknown s := by
  induction m generalizing s with
  | zero => simp [count]
  | succ m ih =>
    rw [show 3*(m+1)=3*m+3 by omega,split_count]
    calc
      count (fun v => count unknown (3*m) v) 3 s ≤
          count (fun v => 6^m*unknown v) 3 s := mono (fun v => ih v) _ _
      _ = 6^m*count unknown 3 s := scale _ _ _ _
      _ ≤ 6^m*(6*unknown s) := Nat.mul_le_mul_left _ (facts s).2.1
      _ = 6^(m+1)*unknown s := by rw [Nat.pow_succ,Nat.mul_assoc]

private theorem bounded (f : State → Nat) (hf : ∀ v, f v≤1) (r : Nat) (s : State) :
    count f r s≤2^r := by
  induction r generalizing s with
  | zero => simpa only [count,Nat.pow_zero] using hf s
  | succ r ih =>
    have left := ih (trans s false)
    have right := ih (trans s true)
    rw [count,Nat.pow_succ]
    omega

/-- The exceptional singleton fibres satisfy the same exact
third-order recurrence for either wall and every automaton state. -/
theorem singleton_recurrence (b : Bool) (n : Nat) (s : State) :
    count (single b) (n+3) s=count (single b) (n+2) s+2*count (single b) n s := by
  induction n generalizing s with
  | zero =>
    have h : ∀ (w : Bool) (q : State),
        count (single w) 3 q=count (single w) 2 q+2*count (single w) 0 q := by decide +kernel
    exact h b s
  | succ n ih =>
    change count (single b) (n+3) (trans s false)+count (single b) (n+3) (trans s true)=
      (count (single b) (n+2) (trans s false)+count (single b) (n+2) (trans s true))+
      2*(count (single b) n (trans s false)+count (single b) n (trans s true))
    rw [ih,ih]
    omega

/-- These three initial values and the recurrence determine every
one-step image count exactly. -/
theorem singleton_initial : ∀ b : Bool, count (single b) 0 1=(!b).toNat ∧
    count (single b) 1 1=1 ∧ count (single b) 2 1=2 := by decide +kernel

theorem exact_count (b : Bool) (n : Nat) :
    2*count (present b) (n+1) 1=2^n+count (single b) (n+1) 1 := by
  rw [identity,mult_count,show mass 1=1 by decide,Nat.mul_one]

/-- For n+1 output bits, twice the distinct finite outputs minus the
total number of finite input rows is exactly the number of singleton
fibres. Splitting n+1=3m+r bounds this excess by 6^m 2^r. -/
theorem quarter (b : Bool) (n m r : Nat) (partition : n+1=3*m+r) :
    2^n≤2*count (present b) (n+1) 1 ∧
    2*count (present b) (n+1) 1≤2^n+6^m*2^r := by
  have total := exact_count b n
  have cap : count (single b) (n+1) 1≤6^m*2^r := by
    calc
      count (single b) (n+1) 1 ≤ count unknown (n+1) 1 :=
        mono (fun s => ((facts s).2.2 b).2.2) _ _
      _ = count (fun v => count unknown (3*m) v) r 1 := by rw [partition,split_count]
      _ ≤ count (fun v => 6^m*unknown v) r 1 := mono (fun v => decay m v) _ _
      _ = 6^m*count unknown r 1 := scale _ _ _ _
      _ ≤ 6^m*2^r := Nat.mul_le_mul_left _ (bounded _ (fun v => by unfold unknown; split <;> decide) _ _)
  omega

#print axioms counts_words
#print axioms word_state
#print axioms singleton_recurrence
#print axioms singleton_initial
#print axioms exact_count
#print axioms quarter
end W51.WallImageCount
