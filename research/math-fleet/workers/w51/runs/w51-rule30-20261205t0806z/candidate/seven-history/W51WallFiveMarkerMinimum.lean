import W51WallFiveQuotient
import W51WallFiveMarker

/-! The least number of specified leading inputs for a universal five-stage
reset, even when any fixed finite number of subsequent inputs may be left
free, is fifteen. Exactly two words attain this minimum. -/
namespace W51.WallFiveMarkerMinimum

open W51.WallCascade W51.WallFiveMinimum W51.WallFiveQuotient

def alternating := [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false]

def qrun : List Bool → Nat → Nat
  | [],q => q
  | b::bs,q => qrun bs (transition b q)

private theorem qrun_scalar (xs : List Bool) (s : Nat) (bound : s<1024) :
    qrun xs (color s)=color (scalar xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    have step := diagram ⟨s,bound⟩ b
    change qrun bs (transition b (color s))=color (scalar bs (advanceCode 5 s b))
    rw [← step.2.2.2]
    exact ih _ step.1

private theorem qrun_append (a b : List Bool) (q : Nat) :
    qrun (a++b) q=qrun b (qrun a q) := by
  induction a generalizing q with
  | nil => rfl
  | cons x xs ih => exact ih (transition x q)

/-- Shared-prefix enumeration carries only the images of eleven witnesses
and the reference state. The little-endian numeric audit uses the same
words through a separately implemented scalar search. -/
def candidates : Nat → Nat → List Nat → List (List Bool)
  | 0,base,others => if others.all (fun q => q==base) then [[]] else []
  | n+1,base,others =>
    ((candidates n (transition false base) (others.map (transition false))).map
      (fun ys => false::ys))++
    ((candidates n (transition true base) (others.map (transition true))).map
      (fun ys => true::ys))

private theorem listed (xs : List Bool) (base : Nat) (others : List Nat)
    (agree : ∀ q ∈ others, qrun xs q=qrun xs base) :
    xs ∈ candidates xs.length base others := by
  induction xs generalizing base others with
  | nil =>
    have allEq : others.all (fun q => q==base)=true := by
      apply List.all_eq_true.mpr
      intro q hq
      exact beq_iff_eq.mpr (agree q hq)
    simp [candidates,allEq]
  | cons b bs ih =>
    have next : ∀ q ∈ others.map (transition b), qrun bs q=qrun bs (transition b base) := by
      intro q hq
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
      exact agree s hs
    have sub := ih (transition b base) (others.map (transition b)) next
    cases b <;> simp only [List.length_cons,candidates,List.mem_append,List.mem_map]
    · exact Or.inl ⟨bs,sub,rfl⟩
    · exact Or.inr ⟨bs,sub,rfl⟩

def seeds : List (Fin 1024) := [138,136,69,89,4,6,101,20,22,80,1]
def initialColors := seeds.map (fun s => color s.val)
def bank (t : Nat) := candidates t (color 0) initialColors

private theorem witness_agreement (xs : List Bool) (h : Nat) (m : Marker xs h) :
    ∀ q ∈ initialColors, qrun xs q=qrun xs (color 0) := by
  intro q hq
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hq
  rw [qrun_scalar xs s.val s.isLt,qrun_scalar xs 0 (by decide)]
  exact same_class xs h m _ _ s.isLt (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fourteen_empty : bank 14=[] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fifteen_words : bank 15=[alternating,W51.WallFiveLanguage.start] := by decide +kernel

theorem minimum (xs : List Bool) (h : Nat) (m : Marker xs h) : 15≤xs.length := by
  by_cases short : xs.length≤14
  · exfalso
    let pad := List.replicate (14-xs.length) false
    have len : (xs++pad).length=14 := by simp only [List.length_append,pad,List.length_replicate]; omega
    have images := witness_agreement xs h m
    have extends : ∀ q ∈ initialColors, qrun (xs++pad) q=qrun (xs++pad) (color 0) := by
      intro q hq
      rw [qrun_append,qrun_append,images q hq]
    have found := listed (xs++pad) (color 0) initialColors extends
    change xs++pad ∈ bank (xs++pad).length at found
    rw [len,fourteen_empty] at found
    exact List.not_mem_nil found
  · omega

private theorem shape5 {α : Type} (xs : List α) (size : xs.length=5) :
    ∃ a b c d e, xs=[a,b,c,d,e] := by
  cases xs with
  | nil => contradiction
  | cons a as =>
    cases as with
    | nil => contradiction
    | cons b bs =>
      cases bs with
      | nil => contradiction
      | cons c cs =>
        cases cs with
        | nil => contradiction
        | cons d ds =>
          cases ds with
          | nil => contradiction
          | cons e es =>
            cases es with
            | nil => exact ⟨a,b,c,d,e,rfl⟩
            | cons f fs => simp at size

def forms := [initial 341,initial 85,initial 725,initial 853]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem terminal_forms : ∀ a b c d e : Pair, run alternating [a,b,c,d,e] ∈ forms := by
  decide +kernel

private theorem agrees_tail : ∀ a b c d e : Bool,
    let t := [a,b,c,d,e]
    run t (initial 85)=run t (initial 341) ∧
    run t (initial 725)=run t (initial 341) ∧
    run t (initial 853)=run t (initial 341) := by decide +kernel

private theorem alternating_end (t : List Bool) (len : t.length=5)
    (s : List Pair) (hs : s.length=5) : run (alternating++t) s=run t (initial 341) := by
  obtain ⟨a,b,c,d,e,rfl⟩ := shape5 s hs
  obtain ⟨f,g,h,i,j,rfl⟩ := shape5 t len
  have member := terminal_forms a b c d e
  have eq := agrees_tail f g h i j
  rw [append_run]
  simp only [forms,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with z|z|z|z
  · exact congrArg (run [f,g,h,i,j]) z
  · exact (congrArg (run [f,g,h,i,j]) z).trans eq.1
  · exact (congrArg (run [f,g,h,i,j]) z).trans eq.2.1
  · exact (congrArg (run [f,g,h,i,j]) z).trans eq.2.2

theorem alternating_marker : Marker alternating 5 := by
  intro tail len s t hs ht
  exact (alternating_end tail len s hs).trans (alternating_end tail len t ht).symm

theorem second_marker : Marker W51.WallFiveLanguage.start 4 := by
  intro tail len a b ha hb
  exact W51.WallFiveMarker.resets_with_arbitrary_suffix 0 tail len a b ha hb

theorem optimal_language (p : List Bool) (size : p.length=15) :
    (∃ h, Marker p h) ↔ p=alternating ∨ p=W51.WallFiveLanguage.start := by
  constructor
  · rintro ⟨h,m⟩
    have found := listed p (color 0) initialColors (witness_agreement p h m)
    change p ∈ bank p.length at found
    rw [size,fifteen_words] at found
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using found
  · rintro (rfl|rfl)
    · exact ⟨5,alternating_marker⟩
    · exact ⟨4,second_marker⟩

#print axioms fourteen_empty
#print axioms fifteen_words
#print axioms minimum
#print axioms alternating_marker
#print axioms second_marker
#print axioms optimal_language
end W51.WallFiveMarkerMinimum
