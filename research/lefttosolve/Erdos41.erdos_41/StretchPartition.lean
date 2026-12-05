module
prelude
public import Init

@[expose] public section
namespace Erdos41.StretchPartition

abbrev Run := Nat × Nat

structure Split where
  first : Nat
  rest : List Run

def Split.runs (s : Split) (b : Nat) : List Run := (b,s.first)::s.rest

/-- Every bad edge separates two stretches. Empty stretches are retained
so consecutive exceptional positions require no boundary convention. -/
def scan (bad : Nat → Bool) : Nat → Nat → Split
  | _,0 => ⟨0,[]⟩
  | b,n+1 =>
    let s := scan bad (b+1) n
    if bad b then ⟨0,s.runs (b+1)⟩ else ⟨s.first+1,s.rest⟩

def badCount (bad : Nat → Bool) : Nat → Nat → Nat
  | _,0 => 0
  | b,n+1 => (if bad b then 1 else 0)+badCount bad (b+1) n

def runs (bad : Nat → Bool) (b n : Nat) := (scan bad b n).runs b

def Smooth (bad : Nat → Bool) (b n : Nat) (r : Run) :=
  b≤r.1 ∧ r.1+r.2≤b+n ∧ ∀j,r.1≤j → j<r.1+r.2 → bad j=false

def Separated (x y : Run) := x.1+x.2<y.1

theorem accounting (bad : Nat → Bool) (n b : Nat) :
    (runs bad b n).length=badCount bad b n+1 ∧
    badCount bad b n+((runs bad b n).map Prod.snd).sum=n := by
  induction n generalizing b with
  | zero => simp [runs,scan,badCount,Split.runs]
  | succ n ih =>
    obtain ⟨len,sum⟩ := ih (b+1)
    change (scan bad (b+1) n).rest.length+1=badCount bad (b+1) n+1 at len
    change badCount bad (b+1) n+((scan bad (b+1) n).first+((scan bad (b+1) n).rest.map Prod.snd).sum)=n at sum
    by_cases p : bad b=true
    · simp only [runs,scan,Split.runs,badCount,p,if_true,List.length_cons,List.map_cons,List.sum_cons]
      omega
    · have no : bad b=false := by cases h : bad b <;> simp_all
      simp only [runs,scan,Split.runs,badCount,no,Bool.false_eq_true,if_false,List.length_cons,
        List.map_cons,List.sum_cons]
      omega

theorem members (bad : Nat → Bool) (n b : Nat) : ∀r∈runs bad b n,Smooth bad b n r := by
  induction n generalizing b with
  | zero =>
    intro r hr
    have eq : r=(b,0) := by simpa [runs,scan,Split.runs] using hr
    subst r
    exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ lo hi => by omega⟩
  | succ n ih =>
    let s := scan bad (b+1) n
    have old (r : Run) (hr : r∈s.runs (b+1)) := ih (b+1) r hr
    have reuse (r : Run) (hr : r∈s.runs (b+1)) : Smooth bad b (n+1) r := by
      obtain ⟨lo,hi,clear⟩ := old r hr
      exact ⟨by omega,by omega,clear⟩
    intro r hr
    by_cases p : bad b=true
    · change r∈(scan bad b (n+1)).runs b at hr
      simp only [scan,p,if_true,Split.runs,List.mem_cons] at hr
      rcases hr with rfl|h
      · exact ⟨Nat.le_refl _,by omega,fun _ lo hi => by omega⟩
      · apply reuse
        simpa only [Split.runs,List.mem_cons] using h
    · have no : bad b=false := by cases h : bad b <;> simp_all
      change r∈(scan bad b (n+1)).runs b at hr
      simp only [scan,no,Bool.false_eq_true,if_false,Split.runs,List.mem_cons] at hr
      rcases hr with rfl|h
      · obtain ⟨_,hi,clear⟩ := old (b+1,s.first) List.mem_cons_self
        dsimp only [s] at hi clear
        refine ⟨Nat.le_refl _,by dsimp only at hi ⊢; omega,?_⟩
        intro j lo hi
        by_cases eq : j=b
        · simpa only [eq] using no
        · apply clear j <;> dsimp only at lo hi ⊢ <;> omega
      · exact reuse r (List.mem_cons_of_mem _ h)

theorem separated (bad : Nat → Bool) (n b : Nat) : (runs bad b n).Pairwise Separated := by
  induction n generalizing b with
  | zero => simp [runs,scan,Split.runs]
  | succ n ih =>
    let s := scan bad (b+1) n
    have prev : (s.runs (b+1)).Pairwise Separated := ih (b+1)
    have head := List.pairwise_cons.mp prev
    change ((scan bad b (n+1)).runs b).Pairwise Separated
    by_cases p : bad b=true
    · simp only [scan,p,if_true,Split.runs]
      refine List.pairwise_cons.mpr ⟨?_,prev⟩
      intro x hx
      have order := (members bad n (b+1) x hx).1
      change b+0<x.1
      omega
    · have no : bad b=false := by cases h : bad b <;> simp_all
      simp only [scan,no,Bool.false_eq_true,if_false,Split.runs]
      refine List.pairwise_cons.mpr ⟨?_,head.2⟩
      intro x hx
      have gap := head.1 x hx
      change b+1+s.first<x.1 at gap
      change b+(s.first+1)<x.1
      omega

end Erdos41.StretchPartition
#print axioms Erdos41.StretchPartition.accounting
#print axioms Erdos41.StretchPartition.members
#print axioms Erdos41.StretchPartition.separated
