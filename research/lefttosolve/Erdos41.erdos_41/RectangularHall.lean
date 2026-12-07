module
prelude
public import SortedTripleMask
public import Init.ByCases

@[expose] public section
namespace Erdos41.RectangularHall

abbrev Need := Nat × List Nat

def Fits : List Need → List Nat → Prop
  | [], [] => True
  | r::rs, s::ss => s/2∈r.2 ∧ Fits rs ss
  | _, _ => False

def fitsB : List Need → List Nat → Bool
  | [], [] => true
  | r::rs, s::ss => decide (s/2∈r.2) && fitsB rs ss
  | _, _ => false

theorem fits_sound (rs : List Need) (ss : List Nat) (h : fitsB rs ss=true) : Fits rs ss := by
  induction rs generalizing ss with
  | nil => cases ss <;> simp_all [fitsB,Fits]
  | cons r rs ih =>
    cases ss with
    | nil => simp [fitsB] at h
    | cons s ss =>
      have both := Bool.and_eq_true_iff.mp h
      exact ⟨of_decide_eq_true both.1,ih ss both.2⟩

def cut (keep : Nat → Bool) : List Need → List Nat → List Nat
  | r::ds, c::cs => if keep r.1 then c::cut keep ds cs else cut keep ds cs
  | _, _ => []

private theorem sub (keep : Nat → Bool) (rs : List Need) (ss : List Nat) :
    (cut keep rs ss).Sublist ss := by
  induction rs generalizing ss with
  | nil => simp [cut]
  | cons r rs ih =>
    cases ss with
    | nil => simp [cut]
    | cons s ss =>
      cases h : keep r.1 with
      | false => simpa only [cut,h,Bool.false_eq_true,if_false] using (ih ss).cons s
      | true => simpa only [cut,h,if_true] using (ih ss).cons₂ s

private theorem count (keep : Nat → Bool) (rs : List Need) (ss : List Nat) (h : Fits rs ss) :
    (cut keep rs ss).length=(rs.filter fun r => keep r.1).length := by
  induction rs generalizing ss with
  | nil => simp [cut]
  | cons r rs ih =>
    cases ss with
    | nil => exact False.elim h
    | cons s ss =>
      have next := ih ss h.2
      cases q : keep r.1 <;> simp [cut,List.filter_cons,q,next]

private theorem label_mem (keep : Nat → Bool) (rs : List Need) (ss : List Nat) (h : Fits rs ss)
    (v : Nat) (hv : v∈cut keep rs ss) :
    ∃ r∈rs, keep r.1=true ∧ v/2∈r.2 := by
  induction rs generalizing ss with
  | nil => simp [cut] at hv
  | cons r rs ih =>
    cases ss with
    | nil => exact False.elim h
    | cons s ss =>
      cases q : keep r.1 with
      | false =>
        have m : v∈cut keep rs ss := by simpa [cut,q] using hv
        obtain ⟨z,hz,rest⟩ := ih ss h.2 m
        exact ⟨z,List.mem_cons_of_mem _ hz,rest⟩
      | true =>
        have m : v=s ∨ v∈cut keep rs ss := by simpa [cut,q] using hv
        rcases m with rfl|rest
        · exact ⟨r,(by simp),q,h.1⟩
        · obtain ⟨z,hz,ok⟩ := ih ss h.2 rest
          exact ⟨z,List.mem_cons_of_mem _ hz,ok⟩

/-- Assigning the full demand of each edge to two slots per available output
proves capacity for arbitrary subsets of edges, with their original anchor set. -/
theorem rectangular (keep : Nat → Bool) (rs : List Need) (ss labels : List Nat)
    (h : Fits rs ss) (nd : ss.Nodup)
    (cover : ∀r∈rs,keep r.1=true → ∀v∈r.2,v∈labels) :
    (rs.filter fun r => keep r.1).length ≤ 2*labels.length := by
  let lo := labels.map (fun v => 2*v)
  let hi := labels.map (fun v => 2*v+1)
  have nc := List.Nodup.sublist (sub keep rs ss) nd
  have inside : cut keep rs ss ⊆ lo++hi := by
    intro n hn
    obtain ⟨r,hr,q,v⟩ := label_mem keep rs ss h n hn
    have mem := cover r hr q (n/2) v
    rcases (show n=2*(n/2) ∨ n=2*(n/2)+1 by omega) with a|b
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨n/2,mem,a.symm⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨n/2,mem,b.symm⟩))
  have size := nc.length_le_of_subset inside
  rw [count keep rs ss h] at size
  simp only [lo,hi,List.length_append,List.length_map] at size
  omega

def digits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, s => s%512 :: digits n (s/512)

def confirmed (rs : List Need) (s : Nat) : Bool :=
  let xs := digits rs.length s
  match SortedTripleMask.run 0 xs with
  | none => false
  | some _ => fitsB rs xs

theorem of_confirmed (rs : List Need) (s : Nat) (h : confirmed rs s=true) :
    ∃ xs, Fits rs xs ∧ xs.Nodup := by
  let xs := digits rs.length s
  change (match SortedTripleMask.run 0 xs with | none => false | some _ => fitsB rs xs)=true at h
  cases run : SortedTripleMask.run 0 xs with
  | none => simp [run] at h
  | some t =>
    have f : fitsB rs xs=true := by simpa [run] using h
    exact ⟨xs,fits_sound rs xs f,SortedTripleMask.nodup_of_run run⟩

end Erdos41.RectangularHall
#print axioms Erdos41.RectangularHall.rectangular
#print axioms Erdos41.RectangularHall.of_confirmed
