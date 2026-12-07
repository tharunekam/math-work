module
prelude
public import ExceptionalCharts
public import Init.Data.List.Range
public import Init.Classical
public section
namespace Erdos132.ExceptionalNine.FourCore
open Erdos132.ExceptionalNine

@[expose] def sites (b : Nat) : Nat := #[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,417,418,420,424,432,449,450,452,456,464,480][b]!
@[expose] def containsSite (b : Nat) (x : Site) : Bool := sites b / 2^x.val % 2 == 1
@[expose] def hit (b : Nat) (e : Slot) : Bool :=
  containsSite b (endpoints e).1 && containsSite b (endpoints e).2
@[expose] def blocks : List Nat := List.range 126
@[expose] def ind (p : Bool) : Nat := if p then 1 else 0
@[expose] def count (xs : List Slot) (b : Nat) : Nat :=
  match xs with
  | [] => 0
  | e::tail => ind (hit b e) + count tail b
@[expose] def total (xs : List Nat) (f : Nat → Nat) : Nat :=
  match xs with
  | [] => 0
  | x::tail => f x + total tail f

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem each_edge : ∀ e : Slot, total blocks (fun b => ind (hit b e)) = 21 := by decide +kernel
@[expose] def commonTable : Array (Array Nat) := #[
  #[0,0,0,1,5,15,35,70,0,0,1,5,15,35,70,0,1,5,15,35,70,2,6,16,36,71,9,19,39,74,25,45,80,55,90,105],
  #[0,0,0,1,5,15,35,70,0,0,1,5,15,35,70,0,1,5,15,35,70,3,7,17,37,72,10,20,40,75,26,46,81,56,91,106],
  #[0,0,0,2,6,16,36,71,0,0,2,6,16,36,71,0,3,7,17,37,72,2,6,16,36,71,12,22,42,77,28,48,83,58,93,108],
  #[1,1,2,1,9,19,39,74,1,2,1,9,19,39,74,3,1,10,20,40,75,2,12,22,42,77,9,19,39,74,31,51,86,61,96,111],
  #[5,5,6,9,5,25,45,80,5,6,9,5,25,45,80,7,10,5,26,46,81,12,6,28,48,83,9,31,51,86,25,45,80,65,100,115],
  #[15,15,16,19,25,15,55,90,15,16,19,25,15,55,90,17,20,26,15,56,91,22,28,16,58,93,31,19,61,96,25,65,100,55,90,120],
  #[35,35,36,39,45,55,35,105,35,36,39,45,55,35,105,37,40,46,56,35,106,42,48,58,36,108,51,61,39,111,65,45,115,55,120,105],
  #[70,70,71,74,80,90,105,70,70,71,74,80,90,105,70,72,75,81,91,106,70,77,83,93,108,71,86,96,111,74,100,115,80,120,90,105],
  #[0,0,0,1,5,15,35,70,0,0,1,5,15,35,70,0,1,5,15,35,70,4,8,18,38,73,11,21,41,76,27,47,82,57,92,107],
  #[0,0,0,2,6,16,36,71,0,0,2,6,16,36,71,0,4,8,18,38,73,2,6,16,36,71,13,23,43,78,29,49,84,59,94,109],
  #[1,1,2,1,9,19,39,74,1,2,1,9,19,39,74,4,1,11,21,41,76,2,13,23,43,78,9,19,39,74,32,52,87,62,97,112],
  #[5,5,6,9,5,25,45,80,5,6,9,5,25,45,80,8,11,5,27,47,82,13,6,29,49,84,9,32,52,87,25,45,80,66,101,116],
  #[15,15,16,19,25,15,55,90,15,16,19,25,15,55,90,18,21,27,15,57,92,23,29,16,59,94,32,19,62,97,25,66,101,55,90,121],
  #[35,35,36,39,45,55,35,105,35,36,39,45,55,35,105,38,41,47,57,35,107,43,49,59,36,109,52,62,39,112,66,45,116,55,121,105],
  #[70,70,71,74,80,90,105,70,70,71,74,80,90,105,70,73,76,82,92,107,70,78,84,94,109,71,87,97,112,74,101,116,80,121,90,105],
  #[0,0,0,3,7,17,37,72,0,0,4,8,18,38,73,0,3,7,17,37,72,3,7,17,37,72,14,24,44,79,30,50,85,60,95,110],
  #[1,1,3,1,10,20,40,75,1,4,1,11,21,41,76,3,1,10,20,40,75,3,14,24,44,79,10,20,40,75,33,53,88,63,98,113],
  #[5,5,7,10,5,26,46,81,5,8,11,5,27,47,82,7,10,5,26,46,81,14,7,30,50,85,10,33,53,88,26,46,81,67,102,117],
  #[15,15,17,20,26,15,56,91,15,18,21,27,15,57,92,17,20,26,15,56,91,24,30,17,60,95,33,20,63,98,26,67,102,56,91,122],
  #[35,35,37,40,46,56,35,106,35,38,41,47,57,35,107,37,40,46,56,35,106,44,50,60,37,110,53,63,40,113,67,46,117,56,122,106],
  #[70,70,72,75,81,91,106,70,70,73,76,82,92,107,70,72,75,81,91,106,70,79,85,95,110,72,88,98,113,75,102,117,81,122,91,106],
  #[2,3,2,2,12,22,42,77,4,2,2,13,23,43,78,3,3,14,24,44,79,2,12,22,42,77,12,22,42,77,34,54,89,64,99,114],
  #[6,7,6,12,6,28,48,83,8,6,13,6,29,49,84,7,14,7,30,50,85,12,6,28,48,83,12,34,54,89,28,48,83,68,103,118],
  #[16,17,16,22,28,16,58,93,18,16,23,29,16,59,94,17,24,30,17,60,95,22,28,16,58,93,34,22,64,99,28,68,103,58,93,123],
  #[36,37,36,42,48,58,36,108,38,36,43,49,59,36,109,37,44,50,60,37,110,42,48,58,36,108,54,64,42,114,68,48,118,58,123,108],
  #[71,72,71,77,83,93,108,71,73,71,78,84,94,109,71,72,79,85,95,110,72,77,83,93,108,71,89,99,114,77,103,118,83,123,93,108],
  #[9,10,12,9,9,31,51,86,11,13,9,9,32,52,87,14,10,10,33,53,88,12,12,34,54,89,9,31,51,86,31,51,86,69,104,119],
  #[19,20,22,19,31,19,61,96,21,23,19,32,19,62,97,24,20,33,20,63,98,22,34,22,64,99,31,19,61,96,31,69,104,61,96,124],
  #[39,40,42,39,51,61,39,111,41,43,39,52,62,39,112,44,40,53,63,40,113,42,54,64,42,114,51,61,39,111,69,51,119,61,124,111],
  #[74,75,77,74,86,96,111,74,76,78,74,87,97,112,74,79,75,88,98,113,75,77,89,99,114,77,86,96,111,74,104,119,86,124,96,111],
  #[25,26,28,31,25,25,65,100,27,29,32,25,25,66,101,30,33,26,26,67,102,34,28,28,68,103,31,31,69,104,25,65,100,65,100,125],
  #[45,46,48,51,45,65,45,115,47,49,52,45,66,45,116,50,53,46,67,46,117,54,48,68,48,118,51,69,51,119,65,45,115,65,125,115],
  #[80,81,83,86,80,100,115,80,82,84,87,80,101,116,80,85,88,81,102,117,81,89,83,103,118,83,86,104,119,86,100,115,80,125,100,115],
  #[55,56,58,61,65,55,55,120,57,59,62,66,55,55,121,60,63,67,56,56,122,64,68,58,58,123,69,61,61,124,65,65,125,55,120,120],
  #[90,91,93,96,100,90,120,90,92,94,97,101,90,121,90,95,98,102,91,122,91,99,103,93,123,93,104,96,124,96,100,125,100,120,90,120],
  #[105,106,108,111,115,120,105,105,107,109,112,116,121,105,105,110,113,117,122,106,106,114,118,123,108,108,119,124,111,111,125,115,115,120,120,105]]
@[expose] def common (a b : Slot) : Fin 126 :=
  ⟨commonTable[a.val]![b.val]! % 126, Nat.mod_lt _ (by decide)⟩
theorem common_checked : ∀ a b : Slot, hit (common a b).val a=true ∧ hit (common a b).val b=true := by decide +kernel
theorem common_block (a b : Slot) : ∃ j : Fin 126, hit j.val a = true ∧ hit j.val b = true :=
  ⟨common a b,common_checked a b⟩

private theorem blocks_small : blocks.all (fun i => decide (i<126)) = true := by decide +kernel
private theorem block_mem : ∀ b : Fin 126, b.val ∈ blocks := by decide +kernel

private theorem total_add (xs : List Nat) (f g : Nat → Nat) :
    total xs (fun b => f b+g b) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total,ih]; omega

theorem incidence (xs : List Slot) : total blocks (count xs) = 21*xs.length := by
  induction xs with
  | nil =>
    change total blocks (fun _ => 0) = 0
    decide +kernel
  | cons e tail ih =>
    change total blocks (fun b => ind (hit b e)+count tail b) = _
    rw [total_add,each_edge,ih,List.length_cons]
    omega

private theorem at_least_one (xs : List Nat) (f : Nat → Nat) (pos : ∀ x∈xs, 0<f x) :
    xs.length≤total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have a := pos x (by simp)
    have h := ih (fun b hb => pos b (by simp [hb]))
    simp only [List.length_cons,total]
    omega

private theorem one_extra (xs : List Nat) (f : Nat → Nat) (pos : ∀ x∈xs, 0<f x)
    (b : Nat) (inList : b∈xs) (extra : 1<f b) : xs.length<total xs f := by
  induction xs with
  | nil => simp at inList
  | cons a tail ih =>
    have positive := pos a (by simp)
    have rest : ∀ x∈tail, 0<f x := fun x hx => pos x (by simp [hx])
    rcases List.mem_cons.mp inList with eq|mem
    · subst a
      have h := at_least_one tail f rest
      simp only [List.length_cons,total]
      omega
    · have h := ih rest mem
      simp only [List.length_cons,total]
      omega

private theorem absent_of_zero (xs : List Slot) (b : Nat) (zero : count xs b=0) :
    ∀ e∈xs, hit b e=false := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    intro e he
    have az : hit b a=false := by
      cases h : hit b a <;> simp [count,ind,h] at *
    have rest : count tail b=0 := by simpa [count,az,ind] using zero
    rcases List.mem_cons.mp he with rfl|ht
    · exact az
    · exact ih rest e ht

/-- Fewer than seven marked pairs cannot meet all 126 four-site subsets.
    The equality case is strict because two marks always occur together. -/
theorem clean_four (xs : List Slot) (bound : xs.length≤6) :
    ∃ b : Fin 126, ∀ e∈xs, hit b.val e=false := by
  apply Classical.byContradiction
  intro no
  have pos : ∀ b∈blocks, 0<count xs b := by
    intro b hb
    have lt : b<126 := of_decide_eq_true (List.all_eq_true.mp blocks_small b hb)
    by_cases eq : count xs b=0
    · exact False.elim (no ⟨⟨b,lt⟩,absent_of_zero xs b eq⟩)
    · omega
  have len : blocks.length=126 := by decide +kernel
  have totalMarks := incidence xs
  have atLeast := at_least_one blocks (count xs) pos
  have exactly : xs.length=6 := by omega
  cases xs with
  | nil => simp at exactly
  | cons a tail =>
    cases tail with
    | nil => simp at exactly
    | cons c tail =>
      obtain ⟨b, ha, hc⟩ := common_block a c
      have extra : 1<count (a::c::tail) b.val := by
        simp [count,ind,ha,hc] <;> omega
      have higher := one_extra blocks (count (a::c::tail)) pos b.val
        (block_mem b) extra
      omega

@[expose] def fourSite (b : Fin 126) (i : Fin 4) : Site :=
  ⟨(#[2358,3087,3168,3177,3178,3816,3897,3906,3907,3978,3987,3988,3996,3997,3998,4545,4626,4635,4636,4707,4716,4717,4725,4726,4727,4788,4797,4798,4806,4807,4808,4815,4816,4817,4818,5274,5355,5364,5365,5436,5445,5446,5454,5455,5456,5517,5526,5527,5535,5536,5537,5544,5545,5546,5547,5598,5607,5608,5616,5617,5618,5625,5626,5627,5628,5634,5635,5636,5637,5638,6003,6084,6093,6094,6165,6174,6175,6183,6184,6185,6246,6255,6256,6264,6265,6266,6273,6274,6275,6276,6327,6336,6337,6345,6346,6347,6354,6355,6356,6357,6363,6364,6365,6366,6367,6408,6417,6418,6426,6427,6428,6435,6436,6437,6438,6444,6445,6446,6447,6448,6453,6454,6455,6456,6457,6458][b.val]! / 9^i.val) % 9, Nat.mod_lt _ (by decide)⟩

theorem four_site_chart : ∀ b : Fin 126,
    (∀ i j : Fin 4, fourSite b i=fourSite b j → i=j) ∧
    (∀ i : Fin 4, containsSite b.val (fourSite b i)=true) := by decide +kernel

theorem independent_four (xs : List Slot) (bound : xs.length≤6) :
    ∃ p : Fin 4 → Site, (∀ i j, p i=p j → i=j) ∧
      ∀ e∈xs, ∀ i j, ¬ ((endpoints e).1=p i ∧ (endpoints e).2=p j) := by
  obtain ⟨b, cleared⟩ := clean_four xs bound
  obtain ⟨inj, included⟩ := four_site_chart b
  refine ⟨fourSite b, inj, ?_⟩
  intro e he i j agree
  have uses := cleared e he
  simp only [hit, agree.1, agree.2, included, Bool.true_and] at uses

end Erdos132.ExceptionalNine.FourCore
#print axioms Erdos132.ExceptionalNine.FourCore.each_edge
#print axioms Erdos132.ExceptionalNine.FourCore.common_block
#print axioms Erdos132.ExceptionalNine.FourCore.incidence
#print axioms Erdos132.ExceptionalNine.FourCore.clean_four
#print axioms Erdos132.ExceptionalNine.FourCore.independent_four
