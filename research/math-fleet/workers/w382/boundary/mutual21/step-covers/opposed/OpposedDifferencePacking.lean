import Std

namespace Erdos142Interval90.OpposedDifferences

set_option maxHeartbeats 0
set_option maxRecDepth 65536

/-- Physical positions are numbered 0 through 89. -/
def termsOn (w a d : Nat) : Bool :=
  [a,a+d,a+2*d,a+3*d].all w.testBit

def Window (w a d : Nat) : Prop :=
  0 < d ∧ a+3*d < 90 ∧ termsOn w a d = true

def windows : List (Nat × Nat) :=
  (List.range 90).flatMap (fun a => (List.range 30).map (fun d => (a,d)))

def active (w : Nat) (p : Nat × Nat) : Bool :=
  decide (0 < p.2 ∧ p.1+3*p.2 < 90) && termsOn w p.1 p.2

def progressions (w : Nat) := windows.filter (active w)

theorem mem_progressions {w a d : Nat} : (a,d) ∈ progressions w ↔ Window w a d := by
  constructor
  · intro mem
    have h := Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2
    have range : 0 < d ∧ a+3*d < 90 := of_decide_eq_true h.1
    exact ⟨range.1,range.2,h.2⟩
  · rintro ⟨pos,room,on⟩
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_flatMap.mpr
      refine ⟨a,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_map.mpr
      exact ⟨d,List.mem_range.mpr (by omega),rfl⟩
    · simp [active,pos,room,on]

def leftCount (w : Nat) := (List.range 45).countP w.testBit
def rightCount (w : Nat) := (List.range 45).countP (fun i => w.testBit (45+i))

/-- Both halves avoid internal progressions. A crossing progression has exactly
two sites in each half, since the two directions of the 3+1 test pass. -/
def Opposed (w : Nat) : Prop :=
  w < 2^90 ∧ leftCount w = 21 ∧ rightCount w = 20 ∧
    ∀ a d, Window w a d → a+d < 45 ∧ 45 ≤ a+2*d

structure Sample where
  word : Nat
  steps : List Nat

def checked (s : Sample) : Bool :=
  decide (s.word < 2^90 ∧ leftCount s.word = 21 ∧ rightCount s.word = 20) &&
    (progressions s.word).all (fun p =>
      decide (p.1+p.2 < 45 ∧ 45 ≤ p.1+2*p.2) && s.steps.contains p.2)

theorem facts {s : Sample} (ok : checked s = true) :
    Opposed s.word ∧ (∀ a d, Window s.word a d → d ∈ s.steps) := by
  have both := Bool.and_eq_true_iff.mp ok
  have counts : s.word < 2^90 ∧ leftCount s.word = 21 ∧ rightCount s.word = 20 :=
    of_decide_eq_true both.1
  have row (a d : Nat) (h : Window s.word a d) :
      (a+d < 45 ∧ 45 ≤ a+2*d) ∧ d ∈ s.steps := by
    have entry := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp both.2 (a,d) (mem_progressions.mpr h))
    exact ⟨of_decide_eq_true entry.1,List.contains_iff_mem.mp entry.2⟩
  exact ⟨⟨counts.1,counts.2.1,counts.2.2,fun a d h => (row a d h).1⟩,
    fun a d h => (row a d h).2⟩

def apart (xs ys : List Nat) : Bool := xs.all (fun d => !ys.contains d)

theorem packing {menus : List (List Nat)} {D : List Nat}
    (disjoint : menus.Pairwise (fun a b => apart a b = true))
    (covered : ∀ m ∈ menus, ∃ d ∈ m, d ∈ D) : menus.length ≤ D.length := by
  induction menus generalizing D with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp disjoint
    obtain ⟨d,chosen,paid⟩ := covered m (by simp)
    have remaining : ms.length ≤ (D.erase d).length := by
      apply ih tail
      intro s mem
      have apartThis := List.all_eq_true.mp (first s mem) d chosen
      have absent : d ∉ s := by simpa using apartThis
      obtain ⟨x,ok,hx⟩ := covered s (by simp [mem])
      have ne : x ≠ d := fun eq => absent (eq ▸ ok)
      exact ⟨x,ok,(List.mem_erase_of_ne ne).mpr hx⟩
    have positive := List.length_pos_of_mem paid
    rw [List.length_erase_of_mem paid] at remaining
    simp only [List.length_cons]
    omega

def samples : List Sample := [
  ⟨1037990836568793236066642103,[5]⟩,
  ⟨1055298868892630324751743159,[19]⟩,
  ⟨1037990836604026807030766135,[20]⟩,
  ⟨1146612644380029238596712631,[23]⟩,
  ⟨1147488597582887149472198094,[24]⟩,
  ⟨1146574865448166281435003063,[25]⟩,
  ⟨885924659107591675207342647,[4,17]⟩,
  ⟨1143235712776443064421845911,[7,29]⟩,
  ⟨1149720939184935087669523885,[3,12,21]⟩,
  ⟨1064730429880821095225997495,[2,9,26]⟩,
  ⟨1056730736882862250423498157,[15,16,27]⟩,
  ⟨1146621950945682968324746555,[8,22,28]⟩,
  ⟨1067805617357068825578474299,[1,6,10,18]⟩]

private theorem checked_samples : samples.all checked = true := by decide +kernel

private theorem disjoint_menus : (samples.map Sample.steps).Pairwise
    (fun a b => apart a b = true) := by decide +kernel

/-- A family of common differences that detects a 4-AP in every 21+20
opposed board must contain at least thirteen distinct natural numbers. -/
theorem thirteen_differences {D : List Nat}
    (covers : ∀ w, Opposed w → ∃ a d, Window w a d ∧ d ∈ D) :
    13 ≤ D.eraseDups.length := by
  have count : (samples.map Sample.steps).length = 13 := by decide
  rw [← count]
  apply packing disjoint_menus
  intro s mem
  obtain ⟨r,selected,eq⟩ := List.mem_map.mp mem
  subst s
  have valid := facts (List.all_eq_true.mp checked_samples r selected)
  obtain ⟨a,d,on,chosen⟩ := covers r.word valid.1
  exact ⟨d,valid.2 a d on,List.mem_eraseDups.mpr chosen⟩

#print axioms mem_progressions
#print axioms packing
#print axioms thirteen_differences

end Erdos142Interval90.OpposedDifferences
