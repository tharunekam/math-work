import APFromModel

namespace Green17PairCover
set_option maxRecDepth 300000
set_option maxHeartbeats 0
open GreenAPWindow

/-- Two selected red sites force the third site of their progression to be blue. -/
def blocks (p q y : Nat) : Bool :=
  decide (p < q ∧ (y+q=2*p ∨ p+y=2*q ∨ p+q=2*y))

def covers (red : List Nat) (a d : Nat) : Bool :=
  (List.range 17).all (fun j => red.any (fun p => red.any (fun q => blocks p q (a+j*d))))

private theorem pair_forces {f : Nat → Bool} {n b p q y : Nat}
    (hr : RedFree n f) (hp : f (b+p) = true) (hq : f (b+q) = true)
    (bp : b+p<n) (bq : b+q<n) (by' : b+y<n) (blocked : blocks p q y = true) :
    f (b+y) ≠ true := by
  intro hy
  have ar : p < q ∧ (y+q=2*p ∨ p+y=2*q ∨ p+q=2*y) := of_decide_eq_true blocked
  rcases ar with ⟨lt, h | h | h⟩
  · apply hr (b+y) (p-y) (by omega) (by omega) hy
    · rw [show b+y+(p-y)=b+p by omega]
      exact hp
    · rw [show b+y+2*(p-y)=b+q by omega]
      exact hq
  · apply hr (b+p) (q-p) (by omega) (by omega) hp
    · rw [show b+p+(q-p)=b+q by omega]
      exact hq
    · rw [show b+p+2*(q-p)=b+y by omega]
      exact hy
  · apply hr (b+p) (y-p) (by omega) (by omega) hp
    · rw [show b+p+(y-p)=b+y by omega]
      exact hy
    · rw [show b+p+2*(y-p)=b+q by omega]
      exact hq

theorem exclude {f : Nat → Bool} (n b width a d : Nat) (red : List Nat)
    (fits : b+width ≤ n) (hd : 0 < d) (edge : a+16*d < width)
    (bounds : red.all (fun p => decide (p < width)) = true) (cert : covers red a d = true)
    (hr : RedFree n f) (hb : BlueFree n f) :
    ¬ ∀ x ∈ red, f (b+x) = true := by
  intro allred
  obtain ⟨j, hj⟩ := hb (b+a) d hd (by omega)
  have mem : j.val ∈ List.range 17 := List.mem_range.mpr j.isLt
  have c := List.all_eq_true.mp cert j.val mem
  obtain ⟨p, hp, rest⟩ := List.any_eq_true.mp c
  obtain ⟨q, hq, related⟩ := List.any_eq_true.mp rest
  have pf : p < width := of_decide_eq_true (List.all_eq_true.mp bounds p hp)
  have qf : q < width := of_decide_eq_true (List.all_eq_true.mp bounds q hq)
  have bound : j.val * d ≤ 16 * d := Nat.mul_le_mul_right d (by omega)
  apply pair_forces hr (allred p hp) (allred q hq) (by omega) (by omega) (by omega) related
  simpa only [Nat.add_assoc] using hj

structure Pattern where
  width : Nat
  start : Nat
  step : Nat
  red : List Nat
  deriving Repr

def Pattern.good (p : Pattern) : Bool :=
  decide (0 < p.step ∧ p.start + 16*p.step < p.width) &&
  (p.red.all (fun x => decide (x < p.width)) && covers p.red p.start p.step)

theorem pattern_excluded {f : Nat → Bool} {n b : Nat} {p : Pattern}
    (cert : p.good = true) (fits : b+p.width ≤ n)
    (hr : RedFree n f) (hb : BlueFree n f) :
    ¬ ∀ x ∈ p.red, f (b+x) = true := by
  have c := Bool.and_eq_true_iff.mp cert
  have g : 0 < p.step ∧ p.start+16*p.step < p.width := of_decide_eq_true c.1
  have s := Bool.and_eq_true_iff.mp c.2
  exact exclude n b p.width p.start p.step p.red fits g.1 g.2 s.1 s.2 hr hb

def pattern1F : Pattern := ⟨242,0,1,[18,22,29,31,35,47,54,60,116,122,232,238,241]⟩
def pattern1B : Pattern := ⟨242,225,1,[0,3,9,119,125,181,187,194,206,210,212,219,223]⟩
def pattern2F : Pattern := ⟨253,0,13,[18,22,31,35,60,83,100,113,120,122,175,238,252]⟩
def pattern2B : Pattern := ⟨253,44,13,[0,14,77,130,132,139,152,169,192,217,221,230,234]⟩
def pattern3F : Pattern := ⟨257,0,16,[60,92,100,116,120,122,141,150,154,168,189,252]⟩
def pattern3B : Pattern := ⟨257,0,16,[4,67,88,102,106,115,134,136,140,156,164,196]⟩
def pattern4F : Pattern := ⟨243,162,5,[0,65,121,136,171,184,201,203,214,220,223]⟩
def pattern4B : Pattern := ⟨243,0,5,[19,22,28,39,41,58,71,106,121,177,242]⟩

def catalog : List Pattern := [pattern1F,pattern1B,pattern2F,pattern2B,pattern3F,pattern3B,pattern4F,pattern4B]

private theorem checked : catalog.all Pattern.good = true := by decide +kernel

theorem original_excludes (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    (p : Pattern) (hp : p ∈ catalog) (b : Nat) (fits : b+p.width ≤ 278) :
    ¬ ∀ x ∈ p.red, f (b+x) = true := by
  have hs := model_APs f hf
  exact pattern_excluded (List.all_eq_true.mp checked p hp) fits hs.1 hs.2


def original34 : List Nat := [15,19,26,28,32,44,46,51,57,72,80,89,94,97,110,113,117,119,136,138,147,151,165,167,170,172,186,199,216,218,229,235,238,249]

theorem no_two_right {f : Nat → Bool} {n b : Nat} (fits : b+258 ≤ n)
    (hr : RedFree n f) (hb : BlueFree n f) :
    ¬ ∀ x ∈ original34, f (b+x) = true := by
  intro allred
  have good : pattern4F.good = true := by decide +kernel
  have fit : (b+15) + pattern4F.width ≤ n := by change b+15+243 ≤ n; omega
  apply pattern_excluded good fit hr hb
  intro x hx
  have table : pattern4F.red.all (fun y => original34.contains (15+y)) = true := by decide +kernel
  have inside : 15+x ∈ original34 := by simpa using List.all_eq_true.mp table x hx
  simpa only [Nat.add_assoc] using allred (15+x) inside

theorem no_three_left {f : Nat → Bool} {n b : Nat} (left : 3 ≤ b) (fits : b+256 ≤ n)
    (hr : RedFree n f) (hb : BlueFree n f) :
    ¬ ∀ x ∈ original34, f (b+x) = true := by
  intro allred
  have good : pattern3F.good = true := by decide +kernel
  have fit : (b-3) + pattern3F.width ≤ n := by change b-3+257 ≤ n; omega
  apply pattern_excluded good fit hr hb
  intro x hx
  have table : pattern3F.red.all (fun y => decide (3 ≤ y) && original34.contains (y-3)) = true := by decide +kernel
  have v := Bool.and_eq_true_iff.mp (List.all_eq_true.mp table x hx)
  have lower : 3 ≤ x := of_decide_eq_true v.1
  have inside : x-3 ∈ original34 := by simpa using v.2
  rw [show b-3+x = b+(x-3) by omega]
  exact allred (x-3) inside

private def redCheck (n : Nat) (f : Nat → Bool) : Bool :=
  (List.range n).all (fun a => (List.range n).all (fun d =>
    if 0 < d ∧ a+2*d < n then !(f a && (f (a+d) && f (a+2*d))) else true))

private def blueCheck (n : Nat) (f : Nat → Bool) : Bool :=
  (List.range n).all (fun a => (List.range n).all (fun d =>
    if 0 < d ∧ a+16*d < n then (List.range 17).any (fun j => f (a+j*d)) else true))

private theorem red_of_check {n f} (ok : redCheck n f = true) : RedFree n f := by
  intro a d pos fit ra rb rc
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok a (List.mem_range.mpr (by omega))) d
    (List.mem_range.mpr (by omega))
  simp [if_pos (And.intro pos fit), ra, rb, rc] at h

private theorem blue_of_check {n f} (ok : blueCheck n f = true) : BlueFree n f := by
  intro a d pos fit
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok a (List.mem_range.mpr (by omega))) d
    (List.mem_range.mpr (by omega))
  simp only [if_pos (And.intro pos fit)] at h
  obtain ⟨j, hj, hr⟩ := List.any_eq_true.mp h
  exact ⟨⟨j,List.mem_range.mp hj⟩,hr⟩

def witness259 (x : Nat) : Bool := [16,17,21,28,30,34,46,48,53,59,74,82,91,96,99,112,115,119,121,138,140,149,153,167,169,172,174,188,201,218,220,231,237,240,251].contains x

theorem attained259 : RedFree 259 witness259 ∧ BlueFree 259 witness259 ∧
    ∀ x ∈ original34, witness259 (2+x) = true := by
  refine ⟨red_of_check (by decide +kernel), blue_of_check (by decide +kernel), ?_⟩
  have ok : original34.all (fun x => witness259 (2+x)) = true := by decide +kernel
  exact List.all_eq_true.mp ok

end Green17PairCover
#print axioms Green17PairCover.exclude
#print axioms Green17PairCover.original_excludes
#print axioms Green17PairCover.no_two_right
#print axioms Green17PairCover.no_three_left
#print axioms Green17PairCover.attained259
