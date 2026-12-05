import EisensteinTriangleFamily

namespace Erdos132.EisensteinGradeCriterion

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily

def plus (p q : Site) : Site := (p.1+q.1,p.2+q.2)
def minus (p q : Site) : Site := (p.1-q.1,p.2-q.2)
def step (p : Site) : Site := (p.1+p.2,2*p.2-p.1)
def stretch : Nat → Site → Site
  | 0, z => z
  | n+1, z => stretch n (step z)
def size (p : Site) := normSq p (0,0)
def vector (o : Site) (k : Nat) (p q : Site) := plus o (stretch k (minus p q))
def energy (o : Site) (k : Nat) (p q : Site) := size (vector o k p q)
def bitStep (b c : Bool) : Site := (binary b-binary c,0)

def Top (o : Site) (k : Nat) (w v : List Bool) (s t : Tip) : Prop :=
  ∀ a b : List Bool, a.length=w.length → b.length=v.length → ∀ i j : Tip,
    energy o k (encode a i) (encode b j) ≤ energy o k (encode w s) (encode v t)

class VariationHypotheses : Prop where
  size_pos {p : Site} (ne : p≠(0,0)) : 0<size p
  energy_split (o : Site) (k : Nat) (b c : Bool) (p q : Site) :
    energy o k (prepend b p) (prepend c q)=energy (plus o (stretch k (bitStep b c))) (k+1) p q
  complement_of_top (o : Site) (k : Nat) (w v : List Bool) (s t : Tip)
    (length_eq : w.length=v.length) (top : Top o k w v s t) : v=w.map Bool.not ∧ s≠t

export VariationHypotheses (size_pos energy_split complement_of_top)
variable [verifiedVariation : VariationHypotheses]
include verifiedVariation

def partner : Nat → List Bool → List Bool
  | 0, w => w.map Bool.not
  | _+1, [] => []
  | k+1, b::w => b::partner k w

theorem norm_positive (p q : Site) (hne : p≠q) : 0<normSq p q := by
  have nonzero : minus p q ≠ (0,0) := by
    intro eq
    have h1 := congrArg Prod.fst eq
    have h2 := congrArg Prod.snd eq
    apply hne
    apply Prod.ext <;> dsimp [minus] at h1 h2 ⊢ <;> omega
  simpa [size,normSq,minus] using size_pos nonzero

theorem graded_opposite {b c : Bool} (bc : b ≠ c) (p q : Site) :
    normSq (prepend b p) (prepend c q) ≠ 0 ∧ grade (normSq (prepend b p) (prepend c q))=0 := by
  have diff : binary b ≠ binary c := by cases b <;> cases c <;> simp_all [binary]
  have ne : prepend b p ≠ prepend c q := by
    intro e
    have v := congrArg digit e
    rw [prepend_digit,prepend_digit] at v
    exact diff v
  have positive := norm_positive _ _ ne
  have nz : normSq (prepend b p) (prepend c q) ≠ 0 := by omega
  exact ⟨nz,(grade_iff 0 _ _ nz).mpr ⟨rfl,by simpa [tritAt,prepend_digit] using diff⟩⟩

theorem graded_same (b : Bool) (p q : Site) (nz : normSq p q ≠ 0) :
    normSq (prepend b p) (prepend b q)≠0 ∧
    grade (normSq (prepend b p) (prepend b q)) = grade (normSq p q)+1 := by
  have nonzero : normSq (prepend b p) (prepend b q)≠0 := by rw [prepend_norm]; omega
  refine ⟨nonzero,(grade_iff _ _ _ nonzero).mpr ?_⟩
  have old := (grade_iff (grade (normSq p q)) p q nz).mp rfl
  simpa [address,tritAt,prepend_digit,prepend_shift] using old

private theorem origin_energy (p q : Site) : energy (0,0) 0 p q=normSq p q := by
  dsimp [energy,vector,size,normSq,stretch,plus,minus]
  grind

theorem split_norm (b c : Bool) (p q : Site) :
    normSq (prepend b p) (prepend c q) = energy (bitStep b c) 1 p q := by
  have shiftEq : plus (0,0) (stretch 0 (bitStep b c)) = bitStep b c := by
    apply Prod.ext <;> simp [stretch,plus]
  rw [←origin_energy,energy_split,shiftEq]

def WordTop (k : Nat) (w v : List Bool) (s t : Tip) : Prop :=
  ∀ a b : List Bool, a.length=w.length → b.length=v.length → ∀ i j : Tip,
    normSq (encode a i) (encode b j)≠0 → grade (normSq (encode a i) (encode b j))=k →
    normSq (encode a i) (encode b j) ≤ normSq (encode w s) (encode v t)

/-- At a grade-k maximum the two initial prefixes agree, all remaining
binary letters are complementary, and the terminal tips differ. -/
theorem forced_partner (k : Nat) (w v : List Bool) (s t : Tip)
    (len : w.length=v.length) (valid : k≤w.length)
    (nz : normSq (encode w s) (encode v t) ≠ 0)
    (geq : grade (normSq (encode w s) (encode v t))=k)
    (maximum : WordTop k w v s t) : v=partner k w ∧ s≠t := by
  induction k generalizing w v with
  | zero =>
    cases w with
    | nil =>
      cases v with
      | cons c v => simp at len
      | nil =>
        refine ⟨rfl,?_⟩
        rintro rfl
        apply nz
        simp [normSq]
    | cons b w =>
      cases v with
      | nil => simp at len
      | cons c v =>
        have d := ((grade_iff 0 _ _ nz).mp geq).2
        have bc : b≠c := by
          intro eq
          subst c
          apply d
          simp [encode,tritAt,prepend_digit]
        have top : Top (bitStep b c) 1 w v s t := by
          intro a z ha hz i j
          obtain ⟨mn,mg⟩ := graded_opposite bc (encode a i) (encode z j)
          have h := maximum (b::a) (c::z) (by simp [ha]) (by simp [hz]) i j mn mg
          simpa only [encode,split_norm] using h
        obtain ⟨wv,st⟩ := complement_of_top _ _ w v s t (by simpa using len) top
        have opp : c=(!b) := by cases c <;> cases b <;> simp_all
        exact ⟨by simp [partner,opp,wv],st⟩
  | succ k ih =>
    cases w with
    | nil => simp at valid
    | cons b w =>
      cases v with
      | nil => simp at len
      | cons c v =>
        have eq : b=c := by
          apply Classical.byContradiction
          intro opp
          have e := (graded_opposite opp (encode w s) (encode v t)).2
          change grade (normSq (prepend b (encode w s)) (prepend c (encode v t)))=k+1 at geq
          omega
        subst c
        have nt : normSq (encode w s) (encode v t) ≠ 0 := by
          intro zero
          apply nz
          simp [encode,prepend_norm,zero]
        have e := (graded_same b (encode w s) (encode v t) nt).2
        change grade (normSq (prepend b (encode w s)) (prepend b (encode v t)))=k+1 at geq
        have gt : grade (normSq (encode w s) (encode v t))=k := by omega
        have tail_max : WordTop k w v s t := by
          intro a z ha hz i j hne gr
          obtain ⟨n,g⟩ := graded_same b (encode a i) (encode z j) hne
          rw [gr] at g
          have h := maximum (b::a) (b::z) (by simp [ha]) (by simp [hz]) i j n g
          simp only [encode,prepend_norm] at h
          omega
        obtain ⟨wv,st⟩ := ih w v (by simpa using len) (by simpa using valid) nt gt tail_max
        exact ⟨by simp [partner,wv],st⟩

/-- Every grade from zero through the number of binary digits occurs. -/
theorem exists_grade (m k : Nat) (hk : k≤m) :
    ∃ (w v : List Bool) (i j : Tip), w.length=m ∧ v.length=m ∧
      normSq (encode w i) (encode v j)≠0 ∧ grade (normSq (encode w i) (encode v j))=k := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨[],[],.origin,.unit,rfl,rfl,by decide,(grade_iff 0 _ _ (by decide)).mpr ⟨rfl,by decide⟩⟩
    | succ m =>
      let w := List.replicate m false
      obtain ⟨nz,g⟩ := graded_opposite (b:=false) (c:=true) (by decide) (encode w .origin) (encode w .origin)
      exact ⟨false::w,true::w,.origin,.origin,by simp [w],by simp [w],nz,g⟩
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨w,v,i,j,hw,hv,nz,g⟩ := ih m (by omega)
      obtain ⟨n,gg⟩ := graded_same false (encode w i) (encode v j) nz
      rw [g] at gg
      exact ⟨false::w,false::v,i,j,by simp [hw],by simp [hv],n,gg⟩

end Erdos132.EisensteinGradeCriterion

#print axioms Erdos132.EisensteinGradeCriterion.forced_partner
#print axioms Erdos132.EisensteinGradeCriterion.exists_grade
