import W51ExtremalWave

/-! The backward white-phase count adapts Rule30PrizeKit's
Rule30SparseWhitePeriods.period_le_white_span, at sponsor main
7523eff8b196afe2895f45ec5182b4565d6db7f0. That source supplies the
masked Jen obstruction and the backward counting argument. Here the
black-run readiness cost is the attained physical reset extremum. -/
namespace W51.SparseWhiteExtremal
open W51.SevenHistory W51.BlackWave W51.ExtremalWave W51.ResetExtremalCost

def count (f : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count f (a+1) n+(if f a then 0 else 1)

private theorem count_last (f : Nat → Bool) (a n : Nat) :
    count f a (n+1)=count f a n+(if f (a+n) then 0 else 1) := by
  induction n generalizing a with
  | zero => simp [count]
  | succ n ih =>
    change count f (a+1) (n+1)+(if f a then 0 else 1)=
      (count f (a+1) n+(if f a then 0 else 1))+(if f (a+(n+1)) then 0 else 1)
    rw [ih (a+1),show a+1+n=a+(n+1) by omega]
    omega

theorem count_period (f : Nat → Bool) (T P d : Nat)
    (clock : ∀ t, T≤t → f (t+P)=f t) : count f (T+d) P=count f T P := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have cut := count_last f (T+d) P
    change count f (T+d+1) P+(if f (T+d) then 0 else 1)=
      count f (T+d) P+(if f (T+d+P) then 0 else 1) at cut
    rw [clock (T+d) (by omega),ih] at cut
    rw [show T+(d+1)=T+d+1 by omega]
    omega

theorem budget_mono (j k : Nat) (before : j≤k) : budget j≤budget k := by
  have increment (i : Nat) : budget i≤budget (i+1) := by
    rw [budget]
    split <;> omega
  induction k with
  | zero =>
    have : j=0 := by omega
    subst j
    exact Nat.le_refl _
  | succ k ih =>
    by_cases atEnd : j=k+1
    · subst j
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (increment k)

def whiteSpan : Nat → Nat
  | 0 => 0
  | k+1 => whiteSpan k+budget (whiteSpan k/4+1)

private theorem equal_west {a b z : Bool} (same : xor a z=xor b z) : b=a := by
  cases a <;> cases b <;> cases z <;> simp_all

theorem different_white (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) :
    ∃ v, T+P≤v ∧ s v 0=false ∧ s (v+P) 1≠s v 1 := by
  by_cases yes : ∃ v, T+P≤v ∧ s v 0=false ∧ s (v+P) 1≠s v 1
  · exact yes
  · exfalso
    apply W51.Word13.no_west_pair s start update (T+P) P positive
    · intro t late
      have mask : (s (t+P) 0 || s (t+P) 1)=(s t 0 || s t 1) := by
        rw [clock t (by omega)]
        cases color : s t 0 with
        | true => rfl
        | false =>
          have east : s (t+P) 1=s t 1 := by
            by_cases ok : s (t+P) 1=s t 1
            · exact ok
            · exact False.elim (yes ⟨t,late,color,ok⟩)
          simp only [Bool.false_or,east]
      have old := update t 0
      have later := update (t+P) 0
      change s (t+1) 0=xor (s t (-1)) (s t 0 || s t 1) at old
      change s (t+P+1) 0=xor (s (t+P) (-1)) (s (t+P) 0 || s (t+P) 1) at later
      rw [mask,show t+P+1=(t+1)+P by omega,clock _ (by omega),old] at later
      exact equal_west later
    · intro t ht
      exact clock t (by omega)

private theorem uncovered (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) :
    ∃ v, T+P≤v ∧ s v 0=false ∧ ∀ a r j, T≤a → EndRun s a r 0 →
      budget j≤r → a+r≤v → a+r+4*j≤v := by
  have found := different_white s start update T P positive clock
  obtain ⟨v,late,white,miss⟩ := found
  refine ⟨v,late,white,?_⟩
  intro a r j beginning source ready after
  by_cases done : a+r+4*j≤v
  · exact done
  · have second : EndRun s (a+P) r 0 := by
      refine ⟨?_,?_⟩
      · intro t lo hi
        have translation : t=(t-P)+P := by omega
        rw [translation,clock _ (by omega)]
        exact source.1 _ (by omega) (by omega)
      · rw [show a+P+r=(a+r)+P by omega,clock _ (by omega)]
        exact source.2
    have same (n : Nat) : s (a+r+n) 0=s (a+P+r+n) 0 := by
      rw [show a+P+r+n=(a+r+n)+P by omega,clock _ (by omega)]
    have agrees := W51.WeightedWave.physical maximum W51.ExtremalWave.deadline s s update update
      a (a+P) r j 0 0 source second ((budget_iff j r).1 ready) same (v-(a+r)) (by omega)
    rw [show a+r+(v-(a+r))=v by omega,show a+P+r+(v-(a+r))=v+P by omega] at agrees
    exact False.elim (miss agrees.symm)

/-- Counting back from a white phase at which the period translate
disagrees on the first eastern cell. The final endpoint is kept white
so every application uses exactly the white-ended pulse theorem. -/
private theorem scan (s : Nat → Int → Bool) (T v : Nat) (white : s v 0=false)
    (miss : ∀ a r j, T≤a → EndRun s a r 0 → budget j≤r → a+r≤v → a+r+4*j≤v)
    (n : Nat) (late : T+n≤v) :
    ∃ l, l≤n ∧ l≤whiteSpan (count (fun t => s t 0) (v-n) n) ∧ s (v-l) 0=false ∧
      ∀ t, v-n≤t → t<v-l → s t 0=true := by
  induction n with
  | zero =>
    exact ⟨0,Nat.le_refl _,Nat.le_refl _,by simpa using white,fun _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨l,prior,bound,off,black⟩ := ih (by omega)
    let f := fun t => s t 0
    have counts : count f (v-(n+1)) (n+1)=count f (v-n) n+(if f (v-(n+1)) then 0 else 1) := by
      rw [count,show v-(n+1)+1=v-n by omega]
    cases color : s (v-(n+1)) 0 with
    | false =>
      have pulse : EndRun s (v-n) (n-l) 0 := by
        refine ⟨fun t lo hi => black t lo (by omega),?_⟩
        rwa [show v-n+(n-l)=v-l by omega]
      have gap : n-l<budget (l/4+1) := by
        by_cases less : n-l<budget (l/4+1)
        · exact less
        · have ends := miss (v-n) (n-l) (l/4+1) (by omega) pulse (by omega) (by omega)
          omega
      have monotone := budget_mono (l/4+1) (whiteSpan (count f (v-n) n)/4+1) (by omega)
      refine ⟨n+1,Nat.le_refl _,?_,color,fun _ _ h => by omega⟩
      change n+1≤whiteSpan (count f (v-(n+1)) (n+1))
      rw [counts,show f (v-(n+1))=false from color]
      change n+1≤whiteSpan (count f (v-n) n)+budget (whiteSpan (count f (v-n) n)/4+1)
      omega
    | true =>
      refine ⟨l,by omega,?_,off,?_⟩
      · change l≤whiteSpan (count f (v-(n+1)) (n+1))
        rw [counts,show f (v-(n+1))=true from color]
        exact bound
      · intro t lo hi
        by_cases first : t=v-(n+1)
        · subst t
          exact color
        · exact black t (by omega) hi

theorem period_le_white_span (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) :
    P≤whiteSpan (count (fun t => s t 0) T P) := by
  obtain ⟨v,late,white,free⟩ := uncovered s start update T P positive clock
  have prev := clock (v-P) (by omega)
  rw [show v-P+P=v by omega,white] at prev
  obtain ⟨l,inside,bound,_,black⟩ := scan s T v white free P (by omega)
  have shift := count_period (fun t => s t 0) T P (v-P-T) clock
  rw [show T+(v-P-T)=v-P by omega] at shift
  rw [shift] at bound
  by_cases long : P≤l
  · omega
  · have hit := black (v-P) (Nat.le_refl _) (by omega)
    rw [←prev] at hit
    contradiction

#print axioms count
#print axioms count_period
#print axioms different_white
#print axioms budget_mono
#print axioms whiteSpan
#print axioms period_le_white_span
end W51.SparseWhiteExtremal
