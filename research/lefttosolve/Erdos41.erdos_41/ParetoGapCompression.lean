module
prelude
public import Init.Data.Int.Basic
public import Init.Data.List.Lemmas
public import Init.ByCases
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.ParetoGapCompression

/-- Lists index the old sites. Equal counts for all Boolean probes mean
equal multisets; singleton probes already determine every multiplicity. -/
def count (b : Nat → Bool) : List Nat → Nat
  | [] => 0
  | i::s => count b s+(if b i then 1 else 0)

def weight (w : Nat → Int) : List Nat → Int
  | [] => 0
  | i::s => w i+weight w s

def BagEq (s t : List Nat) : Prop := ∀b,count b s=count b t

def UniqueUpTo (P : Nat → Prop) (w : Nat → Int) (h : Nat) : Prop :=
  ∀s t : List Nat,(∀i∈s,P i) → (∀i∈t,P i) → s.length=t.length → s.length≤h →
    weight w s=weight w t → BagEq s t

def compressed (w : Nat → Int) (side : Nat → Bool) (d : Int) (i : Nat) : Int :=
  if side i then w i-d else w i

private def scale : Nat → Int → Int
  | 0,_ => 0
  | n+1,x => x+scale n x

private theorem scale_add (n m : Nat) (x : Int) :
    scale (n+m) x=scale n x+scale m x := by
  induction n with
  | zero => simp [scale]
  | succ n ih => rw [Nat.succ_add,scale,scale,ih]; omega

private theorem scale_sum (n : Nat) (x y : Int) :
    scale n (x+y)=scale n x+scale n y := by
  induction n with
  | zero => simp [scale]
  | succ n ih => simp only [scale,ih]; omega

private theorem scale_mono (n : Nat) {x y : Int} (h : x≤y) :
    scale n x≤scale n y := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => simp only [scale]; omega

private theorem scale_lt {n : Nat} (n0 : 0<n) {x y : Int} (h : x<y) :
    scale n x<scale n y := by
  cases n with
  | zero => omega
  | succ n =>
    have le := scale_mono n (Int.le_of_lt h)
    simp only [scale]
    omega

private theorem count_le (b : Nat → Bool) (s : List Nat) : count b s≤s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons i s ih => cases hb : b i <;> simp [count,hb] <;> omega

private theorem undo_shift (w : Nat → Int) (b : Nat → Bool) (d : Int) (s : List Nat) :
    weight (compressed w b d) s+scale (count b s) d=weight w s := by
  induction s with
  | nil => simp [weight,count,scale]
  | cons i s ih =>
    cases hb : b i with
    | false =>
      have n : count b (i::s)=count b s := by simp [count,hb]
      have w0 : compressed w b d i=w i := by simp [compressed,hb]
      rw [n]
      simp only [weight,w0]
      omega
    | true =>
      have n : count b (i::s)=(count b s)+1 := by simp [count,hb]
      have w1 : compressed w b d i=w i-d := by simp [compressed,hb]
      rw [n]
      simp only [weight,w1,scale]
      omega

private theorem extreme (P : Nat → Prop) (w : Nat → Int) (b : Nat → Bool) (c : Int)
    (upper : ∀i,P i → b i=true → c<w i)
    (lower : ∀i,P i → b i=false → w i≤c)
    (s : List Nat) (hs : ∀i∈s,P i) :
    (count b s=s.length → scale s.length (c+1)≤weight w s) ∧
    (count b s=0 → weight w s≤scale s.length c) := by
  induction s with
  | nil => simp [weight,count,scale]
  | cons i s ih =>
    have pi := hs i List.mem_cons_self
    have tail := ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    have lim := count_le b s
    cases hb : b i with
    | false =>
      have wi := lower i pi hb
      have n : count b (i::s)=count b s := by simp [count,hb]
      rw [n]
      simp only [List.length_cons,weight,scale]
      constructor
      · intro z; omega
      · intro z; have small := tail.2 z; omega
    | true =>
      have wi := upper i pi hb
      have n : count b (i::s)=count b s+1 := by simp [count,hb]
      rw [n]
      simp only [List.length_cons,weight,scale]
      constructor
      · intro z; have same : count b s=s.length := by omega
        have large := tail.1 same
        omega
      · intro z; omega

private def pad : Nat → Nat → List Nat → List Nat
  | 0,_,s => s
  | n+1,a,s => a::pad n a s

private theorem pad_len (n a : Nat) (s : List Nat) : (pad n a s).length=n+s.length := by
  induction n with
  | zero => simp [pad]
  | succ n ih => simp only [pad,List.length_cons,ih]; omega

private theorem pad_sum (w : Nat → Int) (n a : Nat) (s : List Nat) :
    weight w (pad n a s)=scale n (w a)+weight w s := by
  induction n with
  | zero => simp [pad,scale]
  | succ n ih => simp only [pad,weight,scale,ih]; omega

private theorem pad_count (b : Nat → Bool) (n a : Nat) (s : List Nat) :
    count b (pad n a s)=(if b a then n else 0)+count b s := by
  induction n with
  | zero => simp [pad]
  | succ n ih => cases ha : b a <;> simp [pad,count,ih,ha] <;> omega

private theorem pad_sites (P : Nat → Prop) (n a : Nat) (s : List Nat)
    (pa : P a) (ps : ∀i∈s,P i) : ∀i∈pad n a s,P i := by
  induction n with
  | zero => exact ps
  | succ n ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|old
    · exact pa
    · exact ih i old

private theorem oriented (P : Nat → Prop) (w : Nat → Int) (b : Nat → Bool)
    (d c : Int) (h u v : Nat) (hpos : 0<h) (old : UniqueUpTo P w (2*h-1))
    (pu : P u) (pv : P v) (anchors : w v=w u+d) (sameSide : b u=b v)
    (upper : ∀i,P i → b i=true → c<compressed w b d i)
    (lower : ∀i,P i → b i=false → compressed w b d i≤c)
    (s t : List Nat) (ps : ∀i∈s,P i) (pt : ∀i∈t,P i)
    (len : s.length=t.length) (cap : s.length≤h)
    (eq : weight (compressed w b d) s=weight (compressed w b d) t)
    (orient : count b t≤count b s) : BagEq s t := by
  let k := count b s-count b t
  have diff : count b s=count b t+k := by dsimp [k]; omega
  have left := count_le b s
  have right := count_le b t
  have small : k<h := by
    by_cases lt : k<h
    · exact lt
    · have full : count b s=s.length := by omega
      have empty : count b t=0 := by omega
      have high := (extreme P _ b c upper lower s ps).1 full
      have low := (extreme P _ b c upper lower t pt).2 empty
      have pos : 0<s.length := by omega
      have step : c<c+1 := by omega
      have strict := scale_lt pos step
      rw [←len] at low
      omega
  have ls := undo_shift w b d s
  have rs := undo_shift w b d t
  rw [diff,scale_add] at ls
  have move : scale k (w v)=scale k (w u)+scale k d := by rw [anchors,scale_sum]
  have balanced : weight w (pad k u s)=weight w (pad k v t) := by
    rw [pad_sum,pad_sum]
    omega
  have bags := old _ _ (pad_sites P k u s pu ps) (pad_sites P k v t pv pt)
    (by rw [pad_len,pad_len,len]) (by rw [pad_len]; omega) balanced
  have sideMatch := bags b
  simp only [pad_count,sameSide] at sideMatch
  have zero : k=0 := by omega
  simpa only [zero,pad] using bags

/-- Subtract d from each upper-block site. A difference d between two
old sites on the same side protects all equalities through order h as
long as the blocks remain strictly separated after the shift. -/
theorem preserves (P : Nat → Prop) (w : Nat → Int) (b : Nat → Bool)
    (d c : Int) (h u v : Nat) (hpos : 0<h) (old : UniqueUpTo P w (2*h-1))
    (pu : P u) (pv : P v) (anchors : w v=w u+d) (sameSide : b u=b v)
    (upper : ∀i,P i → b i=true → c<compressed w b d i)
    (lower : ∀i,P i → b i=false → compressed w b d i≤c) :
    UniqueUpTo P (compressed w b d) h := by
  intro s t ps pt len cap eq
  by_cases le : count b t≤count b s
  · exact oriented P w b d c h u v hpos old pu pv anchors sameSide upper lower s t ps pt len cap eq le
  · have inv := oriented P w b d c h u v hpos old pu pv anchors sameSide upper lower t s pt ps
        len.symm (by omega) eq.symm (by omega)
    exact fun tag => (inv tag).symm

end Erdos41.ParetoGapCompression
#print axioms Erdos41.ParetoGapCompression.preserves

