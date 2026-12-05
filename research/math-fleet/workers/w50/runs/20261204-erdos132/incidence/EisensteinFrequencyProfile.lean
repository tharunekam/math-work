import EisensteinTrianglePairs
import EisensteinTerminalGrade
import Init.Data.List.Pairwise
import Init.Data.List.MinMax

namespace Erdos132.EisensteinCrossCounts

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily
open Erdos132.EisensteinGradePartners Erdos132.EisensteinTrianglePairs

def tipPairs : List (Tip × Tip) :=
  [(.origin,.origin),(.origin,.unit),(.origin,.negativeOmega),
   (.unit,.origin),(.unit,.unit),(.unit,.negativeOmega),
   (.negativeOmega,.origin),(.negativeOmega,.unit),(.negativeOmega,.negativeOmega)]

def blockCount (w v : List Bool) (L : Int) :=
  (tipPairs.filter (fun p => decide (normSq (encode w p.1) (encode v p.2)=L))).length

private theorem mono {α : Type} (xs : List α) (P Q : α → Bool)
    (imp : ∀ x, P x=true → Q x=true) : (xs.filter P).length≤(xs.filter Q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : P a <;> cases hq : Q a <;> simp_all [List.filter] <;> omega

/-- At most two of the nine ordered tip pairs across two distinct
translated triangles can realize the chosen off-diagonal maximum. -/
theorem blockCount_le_two (w v : List Bool) (len : w.length=v.length) (wv : w≠v) (L : Int)
    (bound : ∀ s t, normSq (encode w s) (encode v t)=L → s≠t ∧ MaximalPair w v s t) :
    blockCount w v L≤2 := by
  let P := fun p : Tip×Tip => decide (normSq (encode w p.1) (encode v p.2)=L)
  rcases common_tip w v len wv with ⟨u,ht⟩ | ⟨u,ht⟩
  · let Q := fun p : Tip×Tip => decide (p.1=u ∧ p.2≠u)
    have h := mono tipPairs P Q (by
      intro p hp
      obtain ⟨st,top⟩ := bound p.1 p.2 (of_decide_eq_true hp)
      have eq := ht p.1 p.2 st top
      exact decide_eq_true ⟨eq,fun e => st (eq.trans e.symm)⟩)
    have card : (tipPairs.filter Q).length=2 := by cases u <;> decide
    exact Nat.le_trans h (by omega)
  · let Q := fun p : Tip×Tip => decide (p.2=u ∧ p.1≠u)
    have h := mono tipPairs P Q (by
      intro p hp
      obtain ⟨st,top⟩ := bound p.1 p.2 (of_decide_eq_true hp)
      have eq := ht p.1 p.2 st top
      exact decide_eq_true ⟨eq,fun e => st (e.trans eq.symm)⟩)
    have card : (tipPairs.filter Q).length=2 := by cases u <;> decide
    exact Nat.le_trans h (by omega)

def GradeMaximum (m k : Nat) (L : Int) : Prop :=
  ∀ a b : List Bool, a.length=m → b.length=m → ∀ s t : Tip,
    normSq (encode a s) (encode b t)≠0 → grade (normSq (encode a s) (encode b t))=k →
    normSq (encode a s) (encode b t)≤L

theorem word_block_bound (m k : Nat) (small : k<m) (L : Int) (nz : L≠0)
    (g : grade L=k) (maximum : GradeMaximum m k L) (w v : List Bool)
    (hw : w.length=m) (hv : v.length=m) :
    blockCount w v L≤if v=partner k w then 2 else 0 := by
  have offer (s t : Tip) (eq : normSq (encode w s) (encode v t)=L) :
      WordTop k w v s t := by
    intro a b ha hb i j ne gr
    rw [eq]
    exact maximum a b (ha.trans hw) (hb.trans hv) i j ne gr
  have dataAt (s t : Tip) (eq : normSq (encode w s) (encode v t)=L) :
      v=partner k w ∧ s≠t :=
    forced_partner k w v s t (hw.trans hv.symm) (by omega) (fun z => nz (eq.symm.trans z)) ((congrArg grade eq).trans g)
      (offer s t eq)
  by_cases same : v=partner k w
  · rw [if_pos same]
    have wv : w≠v := by
      intro e
      have f : partner k w=w := same.symm.trans e.symm
      have h := (partner_fixed_iff k w).mp f
      omega
    apply blockCount_le_two w v (hw.trans hv.symm) wv L
    intro s t eq
    exact ⟨(dataAt s t eq).2,pair_top_of_word_top k w v s t (hw.trans hv.symm) wv
      ((congrArg grade eq).trans g) (offer s t eq)⟩
  · rw [if_neg same]
    have impossible (p : Tip×Tip) : normSq (encode w p.1) (encode v p.2)≠L :=
      fun e => same (dataAt p.1 p.2 e).1
    simp [blockCount,impossible]

end Erdos132.EisensteinCrossCounts

#print axioms Erdos132.EisensteinCrossCounts.word_block_bound

namespace Erdos132.EisensteinSparseCounts

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily Erdos132.EisensteinGradePartners
open Erdos132.EisensteinCrossCounts

def words : Nat → List (List Bool)
  | 0 => [[]]
  | m+1 => (words m).map (List.cons false) ++ (words m).map (List.cons true)

theorem words_length (m : Nat) : (words m).length=2^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [words,ih,Nat.pow_succ] <;> omega

theorem words_entry {m : Nat} {w : List Bool} (mem : w ∈ words m) : w.length=m := by
  induction m generalizing w with
  | zero => simpa [words] using congrArg List.length (by simpa [words] using mem : w=[])
  | succ m ih =>
    change w ∈ (words m).map (List.cons false) ++ (words m).map (List.cons true) at mem
    rcases List.mem_append.mp mem with ha | hb
    · obtain ⟨w',hw,rfl⟩ := List.mem_map.mp ha
      simp [ih hw]
    · obtain ⟨w',hw,rfl⟩ := List.mem_map.mp hb
      simp [ih hw]

theorem words_complete (w : List Bool) : w∈words w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b
    · apply List.mem_append.mpr
      exact Or.inl (List.mem_map.mpr ⟨w,ih,rfl⟩)
    · apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨w,ih,rfl⟩)

private theorem bit_nodup (b : Bool) (xs : List (List Bool)) (nd : xs.Nodup) :
    (xs.map (List.cons b)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih tail⟩
    intro mem
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    have e : y=x := (List.cons.inj eq).2
    exact absent (e ▸ hy)

theorem words_nodup (m : Nat) : (words m).Nodup := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    apply List.nodup_append.mpr
    refine ⟨bit_nodup false _ ih,bit_nodup true _ ih,?_⟩
    intro a ha b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hb
    intro e
    exact Bool.false_ne_true (List.cons.inj e).1

def rowCount (vs : List (List Bool)) (w : List Bool) (L : Int) :=
  (vs.map (fun v => blockCount w v L)).sum

private theorem sum_concentrated {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (p : α) (f : α → Nat) (h : ∀ x∈xs, f x≤if x=p then 2 else 0) :
    (xs.map f).sum ≤ if p∈xs then 2 else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have first := h a (by simp)
    have last := ih tail (fun x hx => h x (by simp [hx]))
    by_cases eq : a=p
    · subst a
      simp [absent] at last
      simp at first
      simp
      omega
    · simp [eq] at first
      by_cases inside : p∈xs
      · simp [inside]
        simp [inside] at last
        omega
      · have diff := Ne.symm eq
        simp [inside,diff]
        simp [inside] at last
        omega

theorem rowCount_le_two (m k : Nat) (small : k<m) (L : Int) (nz : L≠0) (g : grade L=k)
    (maximum : GradeMaximum m k L) (w : List Bool) (hw : w.length=m) :
    rowCount (words m) w L≤2 := by
  have lim := sum_concentrated (words m) (words_nodup m) (partner k w) (fun v => blockCount w v L)
    (fun v hv => word_block_bound m k small L nz g maximum w v hw (words_entry hv))
  change ((words m).map (fun v => blockCount w v L)).sum≤2
  split at lim <;> omega

private theorem sum_bounded {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ a∈xs, f a≤2) : (xs.map f).sum≤2*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have aa := h a (by simp)
    have bb := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- Sum over the ordered binary words and the nine ordered tip pairs. -/
def orientedCount (m : Nat) (L : Int) := ((words m).map (fun w => rowCount (words m) w L)).sum

/-- Every external grade maximum has at most 2^m unordered occurrences in
the 3·2^m-point family. The sum explicitly visits all ordered site pairs. -/
theorem sparse_grade_maximum (m k : Nat) (small : k<m) (L : Int) (nz : L≠0)
    (g : grade L=k) (maximum : GradeMaximum m k L) : orientedCount m L/2≤2^m := by
  have lim := sum_bounded (words m) (fun w => rowCount (words m) w L)
    (fun w hw => rowCount_le_two m k small L nz g maximum w (words_entry hw))
  rw [words_length] at lim
  unfold orientedCount
  omega

end Erdos132.EisensteinSparseCounts

#print axioms Erdos132.EisensteinSparseCounts.sparse_grade_maximum

namespace Erdos132.EisensteinSparseWinners

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily Erdos132.EisensteinGradePartners
open Erdos132.EisensteinCrossCounts Erdos132.EisensteinSparseCounts

def norms (m : Nat) : List Int :=
  (words m).flatMap (fun w => (words m).flatMap (fun v =>
    tipPairs.map (fun p => normSq (encode w p.1) (encode v p.2))))

theorem norm_mem (m : Nat) (w v : List Bool) (hw : w.length=m) (hv : v.length=m)
    (s t : Tip) : normSq (encode w s) (encode v t)∈norms m := by
  have wm : w∈words m := hw ▸ words_complete w
  have vm : v∈words m := hv ▸ words_complete v
  have tp : (s,t)∈tipPairs := by cases s <;> cases t <;> decide
  exact List.mem_flatMap.mpr ⟨w,wm,List.mem_flatMap.mpr ⟨v,vm,List.mem_map.mpr ⟨(s,t),tp,rfl⟩⟩⟩

theorem norm_witness (m : Nat) (L : Int) (occ : L∈norms m) :
    ∃ (w v : List Bool) (s t : Tip), w.length=m ∧ v.length=m ∧ normSq (encode w s) (encode v t)=L := by
  obtain ⟨w,hw,rem⟩ := List.mem_flatMap.mp occ
  obtain ⟨v,hv,edge⟩ := List.mem_flatMap.mp rem
  obtain ⟨p,_,eq⟩ := List.mem_map.mp edge
  exact ⟨w,v,p.1,p.2,words_entry hw,words_entry hv,eq⟩

theorem grade_winner (m k : Nat) (small : k<m) :
    ∃ L : Int, L≠0 ∧ grade L=k ∧ L∈norms m ∧ orientedCount m L/2≤2^m := by
  let U := (norms m).filter (fun n => decide (n≠0 ∧ grade n=k))
  have mem (w v : List Bool) (s t : Tip) (hw : w.length=m) (hv : v.length=m)
      (ne : normSq (encode w s) (encode v t)≠0) (g : grade (normSq (encode w s) (encode v t))=k) :
      normSq (encode w s) (encode v t)∈U :=
    List.mem_filter.mpr ⟨norm_mem m w v hw hv s t,decide_eq_true ⟨ne,g⟩⟩
  obtain ⟨w,v,s,t,hw,hv,ne,g⟩ := exists_grade m k (by omega)
  have ex := List.ne_nil_of_mem (mem w v s t hw hv ne g)
  let L := U.max ex
  obtain ⟨occ,cond⟩ := List.mem_filter.mp (List.max_mem ex : L∈U)
  obtain ⟨nz,gl⟩ := of_decide_eq_true cond
  have top : GradeMaximum m k L := by
    intro a b ha hb i j n gr
    exact List.le_max_of_mem (mem a b i j ha hb n gr)
  exact ⟨L,nz,gl,occ,sparse_grade_maximum m k small L nz gl top⟩

end Erdos132.EisensteinSparseWinners

#print axioms Erdos132.EisensteinSparseWinners.grade_winner

namespace Erdos132.EisensteinTerminalCount

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily Erdos132.EisensteinGradePartners
open Erdos132.EisensteinTerminalGrade Erdos132.EisensteinCrossCounts Erdos132.EisensteinSparseCounts

theorem terminal_norm_iff (w v : List Bool) (len : w.length=v.length) (s t : Tip) :
    normSq (encode w s) (encode v t)=3^w.length ↔ w=v ∧ s≠t := by
  constructor
  · intro eq
    have ref := equilateral w .origin .unit (by decide)
    have refpos := norm_positive (encode w .origin) (encode w .unit)
      (fun h => (by decide : Tip.origin≠.unit) (encode_unique w w _ _ rfl h).2)
    rw [ref] at refpos
    have ng : normSq (encode w s) (encode v t)≠0 := by omega
    have rg := same_word_grade w .origin .unit (by decide)
    rw [ref] at rg
    have g := (congrArg grade eq).trans rg
    have words_eq := (final_grade_iff w v s t len ng).mp g
    refine ⟨words_eq,?_⟩
    intro st
    apply ng
    simp [words_eq,st,normSq]
  · rintro ⟨rfl,st⟩
    exact equilateral w s t st

theorem block_terminal (w v : List Bool) (len : w.length=v.length) :
    blockCount w v (3^w.length)=if w=v then 6 else 0 := by
  by_cases eq : w=v
  · subst v
    simp [blockCount,tipPairs,terminal_norm_iff w w rfl]
  · simp [blockCount,tipPairs,terminal_norm_iff w v len,eq]

private theorem sum_indicator {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (p : α) (C : Nat) : (xs.map (fun x => if p=x then C else 0)).sum=if p∈xs then C else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    by_cases pa : p=a
    · subst a; simp [ih tail,ne]
    · simp [ih tail,pa]

theorem terminal_row (m : Nat) (w : List Bool) (hw : w.length=m) :
    rowCount (words m) w (3^m)=6 := by
  have equal : (words m).map (fun v => blockCount w v (3^m))=
      (words m).map (fun v => if w=v then 6 else 0) := by
    apply List.map_congr_left
    intro v hv
    rw [←hw]
    exact block_terminal w v (hw.trans (words_entry hv).symm)
  have mem : w∈words m := hw ▸ words_complete w
  unfold rowCount
  rw [equal,sum_indicator _ (words_nodup m)]
  simp [mem]

private theorem sum_constant {α : Type} (xs : List α) (f : α → Nat) (C : Nat)
    (hc : ∀ x∈xs, f x=C) : (xs.map f).sum=C*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := hc a (by simp)
    have tail := ih (fun x hx => hc x (by simp [hx]))
    simp [first,tail,Nat.mul_succ,Nat.add_comm]

/-- The terminal side occurs in exactly 3·2^m unordered pairs. -/
theorem terminal_count (m : Nat) : orientedCount m (3^m)/2=3*2^m := by
  have cnt := sum_constant (words m) (fun w => rowCount (words m) w (3^m)) 6
    (fun w hw => terminal_row m w (words_entry hw))
  rw [words_length] at cnt
  unfold orientedCount
  omega

end Erdos132.EisensteinTerminalCount

#print axioms Erdos132.EisensteinTerminalCount.terminal_count

namespace Erdos132.EisensteinFamilyProfile

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily Erdos132.EisensteinGradePartners
open Erdos132.EisensteinTerminalGrade Erdos132.EisensteinSparseCounts Erdos132.EisensteinSparseWinners
open Erdos132.EisensteinTerminalCount

/-- Each distinct grade has a realized nonzero squared distance. The last one
occurs in exactly one unordered edge per site, and each of the others occurs
at most once per three sites, in the explicit enumeration of all pairs. -/
theorem frequency_profile (m k : Nat) (valid : k≤m) :
    ∃ L : Int, L≠0 ∧ L∈norms m ∧ grade L=k ∧
      (if k=m then orientedCount m L/2=3*2^m else orientedCount m L/2≤2^m) := by
  by_cases final : k=m
  · subst k
    let w := List.replicate m false
    have hw : w.length=m := by simp [w]
    have side := equilateral w .origin .unit (by decide)
    rw [hw] at side
    have nz := norm_positive (encode w .origin) (encode w .unit)
      (fun eq => (by decide : Tip.origin≠.unit) (encode_unique w w _ _ rfl eq).2)
    rw [side] at nz
    have g := same_word_grade w .origin .unit (by decide)
    rw [side,hw] at g
    have occ := norm_mem m w w hw hw .origin .unit
    rw [side] at occ
    exact ⟨3^m,by omega,occ,g,by simpa using terminal_count m⟩
  · obtain ⟨L,nz,g,occ,bound⟩ := grade_winner m k (by omega)
    exact ⟨L,nz,occ,g,by simpa [final] using bound⟩

end Erdos132.EisensteinFamilyProfile

#print axioms Erdos132.EisensteinFamilyProfile.frequency_profile

