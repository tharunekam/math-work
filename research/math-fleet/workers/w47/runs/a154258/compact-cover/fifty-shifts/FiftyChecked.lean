module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace A154258.Fifty

structure Witness where
  shift : Nat
  s : Nat
  t : Nat
deriving DecidableEq

/-- A pair-valued recurrence makes kernel reduction linear in the index. -/
def fibPair : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => let p := fibPair n; (p.2,p.1+p.2)

theorem fibPair_eq (n : Nat) : fibPair n = (Nat.fib n,Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fibPair,ih,Nat.fib_add_two]

def good (e : Witness) (par : Nat) : Bool :=
  decide (1 < e.s ∧ 1 < e.t ∧
    (((fibPair e.s).1 % 2 = 1) ∨ ((fibPair e.t).1 % 2 = 1)) ∧
    e.shift = (fibPair e.s).1 + (fibPair e.t).1 ^ 2 ∧ (1+e.shift)%2=par)

def missed (w : List Witness) (rs : List (Nat × Nat)) (p : Nat) : Bool :=
  rs.any (fun r => r.1 == p && decide (r.2 < p) && w.all (fun e => e.shift%p != r.2))

/-- All large moduli have an omitted residue by counting. For a small prime the
explicit residue supplied by the certificate is checked against every shift. -/
theorem admissible_of_check {w : List Witness} {rs : List (Nat × Nat)}
    (len : w.length = 50)
    (small : ∀ p : Fin 51, p.val.Prime → missed w rs p.val = true) :
    ∀ p : Nat, p.Prime → ∃ a < p, ∀ e ∈ w, e.shift%p ≠ a := by
  intro p hp
  by_cases h : p < 51
  · have tab := small ⟨p,h⟩ hp
    simp only [missed,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      List.all_eq_true,bne_iff_ne] at tab
    obtain ⟨r,_,⟨_,lt⟩,avoids⟩ := tab
    exact ⟨r.2,lt,avoids⟩
  · let residues := (w.map (fun e => e.shift%p)).toFinset
    have card : residues.card < (Finset.range p).card := by
      calc
        residues.card ≤ (w.map (fun e => e.shift%p)).length := List.toFinset_card_le _
        _ = 50 := by simpa using len
        _ < (Finset.range p).card := by simpa using (by omega : 50 < p)
    obtain ⟨a,ha,hm⟩ := Finset.exists_mem_notMem_of_card_lt_card card
    refine ⟨a,Finset.mem_range.mp ha,?_⟩
    intro e he hEq
    apply hm
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,hEq⟩)

def family0 : List Witness := [
  ⟨9,5,3⟩,
  ⟨11,3,4⟩,
  ⟨17,6,4⟩,
  ⟨27,3,5⟩,
  ⟨35,9,2⟩,
  ⟨59,9,5⟩,
  ⟨65,2,6⟩,
  ⟨69,5,6⟩,
  ⟨77,7,6⟩,
  ⟨119,10,6⟩,
  ⟨171,3,7⟩,
  ⟨177,6,7⟩,
  ⟨237,13,3⟩,
  ⟨297,13,6⟩,
  ⟨441,14,6⟩,
  ⟨585,12,8⟩,
  ⟨611,15,2⟩,
  ⟨635,15,5⟩,
  ⟨779,15,7⟩,
  ⟨1157,2,9⟩,
  ⟨1161,5,9⟩,
  ⟨1169,7,9⟩,
  ⟨1211,10,9⟩,
  ⟨1245,11,9⟩,
  ⟨1389,13,9⟩,
  ⟨1601,17,3⟩,
  ⟨1661,17,6⟩,
  ⟨2585,18,2⟩,
  ⟨2609,18,5⟩,
  ⟨3027,3,10⟩,
  ⟨3059,9,10⟩,
  ⟨3635,15,10⟩,
  ⟨4185,19,3⟩,
  ⟨4245,19,6⟩,
  ⟨5337,19,9⟩,
  ⟨5609,18,10⟩,
  ⟨7929,6,11⟩,
  ⟨7955,9,11⟩,
  ⟨8531,15,11⟩,
  ⟨10505,18,11⟩,
  ⟨10947,21,2⟩,
  ⟨10955,21,4⟩,
  ⟨10971,21,5⟩,
  ⟨11115,21,7⟩,
  ⟨11387,21,8⟩,
  ⟨13971,21,10⟩,
  ⟨17715,22,3⟩,
  ⟨17775,22,6⟩,
  ⟨18867,21,11⟩,
  ⟨20739,4,12⟩]

def residues0 : List (Nat × Nat) := [(2,0),(3,1),(5,3),(7,1),(11,7),(13,5),(17,2),(19,18),(23,18),(29,0),(31,1),(37,5),(41,5),(43,1),(47,1)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem checked0 : family0.length = 50 ∧ family0.all (fun e => good e 0) = true ∧
    ((family0.map Witness.shift).Pairwise (· < ·)) ∧
    (family0.map Witness.shift).getLast? = some 20739 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem admissible0 : ∀ p : Nat, p.Prime → ∃ a < p, ∀ e ∈ family0, e.shift%p ≠ a :=
  admissible_of_check (rs := residues0) checked0.1 (by decide)

def family1 : List Witness := [
  ⟨2,2,2⟩,
  ⟨6,5,2⟩,
  ⟨12,4,4⟩,
  ⟨26,2,5⟩,
  ⟨30,5,5⟩,
  ⟨38,7,5⟩,
  ⟨56,10,2⟩,
  ⟨80,10,5⟩,
  ⟨90,11,2⟩,
  ⟨98,11,4⟩,
  ⟨170,2,7⟩,
  ⟨182,7,7⟩,
  ⟨242,13,4⟩,
  ⟨258,11,7⟩,
  ⟨378,14,2⟩,
  ⟨402,13,7⟩,
  ⟨446,5,8⟩,
  ⟨462,8,8⟩,
  ⟨530,11,8⟩,
  ⟨818,14,8⟩,
  ⟨996,16,4⟩,
  ⟨1428,16,8⟩,
  ⟨1598,17,2⟩,
  ⟨1622,17,5⟩,
  ⟨1766,17,7⟩,
  ⟨3026,2,10⟩,
  ⟨3030,5,10⟩,
  ⟨3038,7,10⟩,
  ⟨3080,10,10⟩,
  ⟨3258,13,10⟩,
  ⟨3402,14,10⟩,
  ⟨4182,19,2⟩,
  ⟨4190,19,4⟩,
  ⟨4206,19,5⟩,
  ⟨4350,19,7⟩,
  ⟨4622,17,10⟩,
  ⟨7206,19,10⟩,
  ⟨7922,2,11⟩,
  ⟨7926,5,11⟩,
  ⟨7976,10,11⟩,
  ⟨8010,11,11⟩,
  ⟨8298,14,11⟩,
  ⟨9518,17,11⟩,
  ⟨12102,19,11⟩,
  ⟨17712,22,2⟩,
  ⟨17720,22,4⟩,
  ⟨17736,22,5⟩,
  ⟨17880,22,7⟩,
  ⟨20736,22,10⟩,
  ⟨25632,22,11⟩]

def residues1 : List (Nat × Nat) := [(2,1),(3,1),(5,4),(7,1),(11,7),(13,3),(17,1),(19,13),(23,0),(29,13),(31,8),(37,0),(41,1),(43,8),(47,3)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem checked1 : family1.length = 50 ∧ family1.all (fun e => good e 1) = true ∧
    ((family1.map Witness.shift).Pairwise (· < ·)) ∧
    (family1.map Witness.shift).getLast? = some 25632 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem admissible1 : ∀ p : Nat, p.Prime → ∃ a < p, ∀ e ∈ family1, e.shift%p ≠ a :=
  admissible_of_check (rs := residues1) checked1.1 (by decide)

def family2 : List Witness := [
  ⟨3,3,2⟩,
  ⟨9,6,2⟩,
  ⟨611,15,2⟩,
  ⟨10947,21,2⟩,
  ⟨196419,27,2⟩,
  ⟨832041,30,2⟩,
  ⟨3524579,33,2⟩,
  ⟨63245987,39,2⟩,
  ⟨267914297,42,2⟩,
  ⟨1134903171,45,2⟩,
  ⟨86267571273,54,2⟩,
  ⟨365435296163,57,2⟩,
  ⟨6557470319843,63,2⟩,
  ⟨27777890035289,66,2⟩,
  ⟨2111485077978051,75,2⟩,
  ⟨37889062373143907,81,2⟩,
  ⟨679891637638612259,87,2⟩,
  ⟨2880067194370816121,90,2⟩,
  ⟨12200160415121876739,93,2⟩,
  ⟨218922995834555169027,99,2⟩,
  ⟨927372692193078999177,102,2⟩,
  ⟨3928413764606871165731,105,2⟩,
  ⟨298611126818977066918553,114,2⟩,
  ⟨1264937032042997393488323,117,2⟩,
  ⟨22698374052006863956975683,123,2⟩,
  ⟨96151855463018422468774569,126,2⟩,
  ⟨7308805952221443105020355491,135,2⟩,
  ⟨131151201344081895336534324867,141,2⟩,
  ⟨2353412818241252672952597492099,147,2⟩,
  ⟨9969216677189303386214405760201,150,2⟩,
  ⟨42230279526998466217810220532899,153,2⟩,
  ⟨757791618667731139247631372100067,159,2⟩,
  ⟨3210056809456107725247980776292057,162,2⟩,
  ⟨13598018856492162040239554477268291,165,2⟩,
  ⟨1033628323428189498226463595560281833,174,2⟩,
  ⟨4378519841510949178490918731459856483,177,2⟩,
  ⟨78569350599398894027251472817058687523,183,2⟩,
  ⟨332825110087067562321196029789634457849,186,2⟩,
  ⟨25299086886458645685589389182743678652931,195,2⟩,
  ⟨453973694165307953197296969697410619233827,201,2⟩,
  ⟨8146227408089084511865756065370647467555939,207,2⟩,
  ⟨34507973060837282187130139035400899082304281,210,2⟩,
  ⟨146178119651438213260386312206974243796773059,213,2⟩,
  ⟨2623059926317798754175087863660165740874359107,219,2⟩,
  ⟨11111460156937785151929026842503960837766832937,222,2⟩,
  ⟨47068900554068939361891195233676009091941690851,225,2⟩,
  ⟨3577855662560905981638959513147239988861837901113,234,2⟩,
  ⟨15156039800290547036315704478931467953361427680643,237,2⟩,
  ⟨271964099255182923543922814194423915162591622175363,243,2⟩,
  ⟨1152058411884454788302593034206568772452674037325129,246,2⟩]

def residues2 : List (Nat × Nat) := [(2,0),(3,1),(5,0),(7,1),(11,0),(13,5),(17,0),(19,0),(23,0),(29,5),(31,0),(37,10),(41,1),(43,1),(47,1)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem checked2 : family2.length = 50 ∧ family2.all (fun e => good e 0) = true ∧
    ((family2.map Witness.shift).Pairwise (· < ·)) ∧
    (family2.map Witness.shift).getLast? = some 1152058411884454788302593034206568772452674037325129 ∧
    family2.all (fun e => e.t == 2) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem admissible2 : ∀ p : Nat, p.Prime → ∃ a < p, ∀ e ∈ family2, e.shift%p ≠ a :=
  admissible_of_check (rs := residues2) checked2.1 (by decide)

def family3 : List Witness := [
  ⟨2,2,2⟩,
  ⟨6,5,2⟩,
  ⟨14,7,2⟩,
  ⟨56,10,2⟩,
  ⟨234,13,2⟩,
  ⟨378,14,2⟩,
  ⟨1598,17,2⟩,
  ⟨4182,19,2⟩,
  ⟨17712,22,2⟩,
  ⟨28658,23,2⟩,
  ⟨75026,25,2⟩,
  ⟨121394,26,2⟩,
  ⟨5702888,34,2⟩,
  ⟨9227466,35,2⟩,
  ⟨24157818,37,2⟩,
  ⟨165580142,41,2⟩,
  ⟨433494438,43,2⟩,
  ⟨1836311904,46,2⟩,
  ⟨2971215074,47,2⟩,
  ⟨12586269026,50,2⟩,
  ⟨53316291174,53,2⟩,
  ⟨139583862446,55,2⟩,
  ⟨956722026042,59,2⟩,
  ⟨2504730781962,61,2⟩,
  ⟨4052739537882,62,2⟩,
  ⟨17167680177566,65,2⟩,
  ⟨44945570212854,67,2⟩,
  ⟨190392490709136,70,2⟩,
  ⟨806515533049394,73,2⟩,
  ⟨1304969544928658,74,2⟩,
  ⟨5527939700884758,77,2⟩,
  ⟨14472334024676222,79,2⟩,
  ⟨61305790721611592,82,2⟩,
  ⟨99194853094755498,83,2⟩,
  ⟨259695496911122586,85,2⟩,
  ⟨420196140727489674,86,2⟩,
  ⟨19740274219868223168,94,2⟩,
  ⟨31940434634990099906,95,2⟩,
  ⟨83621143489848422978,97,2⟩,
  ⟨573147844013817084102,101,2⟩,
  ⟨1500520536206896083278,103,2⟩,
  ⟨6356306993006846248184,106,2⟩,
  ⟨10284720757613717413914,107,2⟩,
  ⟨43566776258854844738106,110,2⟩,
  ⟨184551825793033096366334,113,2⟩,
  ⟨483162952612010163284886,115,2⟩,
  ⟨3311648143516982017180082,119,2⟩,
  ⟨8670007398507948658051922,121,2⟩,
  ⟨14028366653498915298923762,122,2⟩,
  ⟨59425114757512643212875126,125,2⟩]

def residues3 : List (Nat × Nat) := [(2,1),(3,1),(5,0),(7,1),(11,0),(13,5),(17,1),(19,1),(23,1),(29,5),(31,0),(37,10),(41,1),(43,1),(47,1)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem checked3 : family3.length = 50 ∧ family3.all (fun e => good e 1) = true ∧
    ((family3.map Witness.shift).Pairwise (· < ·)) ∧
    (family3.map Witness.shift).getLast? = some 59425114757512643212875126 ∧
    family3.all (fun e => e.t == 2) = true := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem admissible3 : ∀ p : Nat, p.Prime → ∃ a < p, ∀ e ∈ family3, e.shift%p ≠ a :=
  admissible_of_check (rs := residues3) checked3.1 (by decide)

end A154258.Fifty

#print axioms A154258.Fifty.checked0
#print axioms A154258.Fifty.admissible0
#print axioms A154258.Fifty.checked1
#print axioms A154258.Fifty.admissible1
#print axioms A154258.Fifty.checked2
#print axioms A154258.Fifty.admissible2
#print axioms A154258.Fifty.checked3
#print axioms A154258.Fifty.admissible3
