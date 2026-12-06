import W51SparseGapRules
import W51WaveHorizon

/-! A one-pass finite certificate for k trailing white phases can seed
the sponsor's sparse-white pulse recurrence at any k. The endpoint
agreement is for two period translates of the same physical center.
This distinction matters: a two-cycle test at period P supplies no
general bound on a suffix of an arbitrary longer word. -/
namespace W51.SparseContinuation
open W51.SevenHistory W51.StripTemplates W51.SparseWindows W51.SparseWhiteExtremal

def WindowBound (k H : Nat) : Prop :=
  ∀ (s : Nat → Int → Bool), Evolves s → ∀ T P a, T≤a →
    (∀ t, T≤t → s (t+P) 0=s t 0) → ∀ rs : List Nat, rs.length=k →
    follows s a (cycle rs) → s (a+(cycle rs).length) 0=false →
    H<(cycle rs).length → s (a+(cycle rs).length+P) 1=s (a+(cycle rs).length) 1

def next (H : Nat) := H+7*(H/4+1)+2

theorem of_one_pass (k H : Nat)
    (forced : ∀ rs : List Nat, rs.length=k → H<(cycle rs).length → Known (cycle rs)) :
    WindowBound k H := by
  intro s update T P a late clock rs size drive _ long
  exact forced_agreement s update T P a (cycle rs) clock late drive (forced rs size long)

private theorem prefix (s : Nat → Int → Bool) (a : Nat) (u v : List Bool)
    (drive : follows s a (u++v)) : follows s a u := by
  induction u generalizing a with
  | nil => trivial
  | cons b u ih => exact ⟨drive.1,ih (a+1) drive.2⟩

private theorem first_white (s : Nat → Int → Bool) (t : Nat) (rs : List Nat)
    (drive : follows s t (cycle rs)) (last : s (t+(cycle rs).length) 0=false) :
    s t 0=false := by
  cases rs with
  | nil =>
    change s (t+0) 0=false at last
    simpa only [Nat.add_zero] using last
  | cons r rs => exact drive.1

theorem extend (k H : Nat) (prior : WindowBound k H) : WindowBound (k+1) (next H) := by
  intro s update T P a late clock gaps size drive white over
  cases gaps with
  | nil => simp at size
  | cons r rs =>
    have size' : rs.length=k := by
      change rs.length+1=k+1 at size
      omega
    let m := (cycle rs).length
    have cut : (cycle (r::rs)).length=r+1+m := by
      change (false::(List.replicate r true++more rs)).length=r+1+(more rs).length
      rw [List.length_cons,List.length_append,List.length_replicate]
      omega
    have full : follows s (a+1) (List.replicate r true++cycle rs) := drive.2
    have suffix : follows s (a+1+r) (cycle rs) := by
      simpa only [List.length_replicate] using drop_prefix s (a+1) _ _ full
    have pos : a+(cycle (r::rs)).length=a+1+r+m := by rw [cut]; omega
    rw [pos] at white ⊢
    by_cases above : H<m
    · exact prior s update T P (a+1+r) (by omega) clock rs size' suffix white above
    · have release := first_white s (a+1+r) rs suffix white
      have all := W51.SparseGapRules.black_at s (a+1) r (prefix s (a+1) _ _ full)
      have run : W51.BlackWave.EndRun s (a+1) r 0 := by
        refine ⟨?_,release⟩
        intro t lo hi
        have b := all (t-(a+1)) (by omega)
        rwa [show a+1+(t-(a+1))=t by omega] at b
      have translated : W51.BlackWave.EndRun s (a+1+P) r 0 := by
        constructor
        · intro t lo hi
          have e : t=(t-P)+P := by omega
          rw [e,clock _ (by omega)]
          exact run.1 _ (by omega) (by omega)
        · rw [show a+1+P+r=a+1+r+P by omega,clock _ (by omega)]
          exact run.2
      have common (i : Nat) : s (a+1+r+i) 0=s (a+1+P+r+i) 0 := by
        rw [show a+1+P+r+i=(a+1+r+i)+P by omega,clock _ (by omega)]
      have ready : 7*(m/4+1)+2≤r := by
        rw [cut] at over
        dsimp only [next] at over
        omega
      have agreed := W51.WaveHorizon.physical s s update update (a+1) (a+1+P) r (m/4+1)
        0 0 run translated ready common m (by omega)
      change s (a+1+r+m) 1=s (a+1+P+r+m) 1 at agreed
      rw [show a+1+P+r+m=a+1+r+m+P by omega] at agreed
      exact agreed.symm

theorem period_bound (k H : Nat) (proof : WindowBound k H)
    (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (T P : Nat) (positive : 0<P) (clock : ∀ t, T≤t → s (t+P) 0=s t 0)
    (number : count (fun t => s t 0) T P=k) : P≤H := by
  apply Nat.le_of_not_gt
  intro long
  obtain ⟨v,late,white,diff⟩ := different_white s start update T P positive clock
  let a := v-P
  have ha : T≤a := by dsimp only [a]; omega
  have ends : a+P=v := by dsimp only [a]; omega
  have head : s a 0=false := (clock a ha).symm.trans (by rwa [ends])
  let f := fun t => s t 0
  obtain ⟨rs,eq,cnt⟩ := white_window f a P positive head
  have len : (cycle rs).length=P := by
    change (word 0 rs).length=P
    rw [←eq,colors_length]
  have size := count_period f T P (a-T) clock
  rw [show T+(a-T)=a by omega] at size
  have drive : follows s a (cycle rs) := by
    change follows s a (word 0 rs)
    rw [←eq]
    exact drives s a P
  have same := proof s update T P a ha clock rs (cnt.trans (size.trans number)) drive
    (by rwa [len,ends]) (by rwa [len])
  rw [len,ends] at same
  exact diff same

def grow (H : Nat) : Nat → Nat
  | 0 => H
  | r+1 => next (grow H r)

theorem iterated (k H : Nat) (seed : WindowBound k H) (r : Nat) :
    WindowBound (k+r) (grow H r) := by
  induction r with
  | zero => exact seed
  | succ r ih => exact extend (k+r) (grow H r) ih

theorem six_from_five (seed : WindowBound 5 150) : WindowBound 6 418 := extend 5 150 seed
theorem seven_from_five (seed : WindowBound 5 150) : WindowBound 7 1155 := extend 6 418 (six_from_five seed)

#print axioms of_one_pass
#print axioms extend
#print axioms period_bound
#print axioms iterated
#print axioms six_from_five
#print axioms seven_from_five
end W51.SparseContinuation
