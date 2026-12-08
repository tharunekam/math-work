import Init

namespace Erdos132.FixedSixPalette

structure Probe where
  sites : List Nat
  labels : List Nat
  deriving DecidableEq, Repr

structure Row where
  n : Nat
  id : Nat
  word : Nat
  probes : List Probe
  accepted : List (List Int)
  deriving DecidableEq, Repr

def fixed : List Int := [1,3,4,7,9,12]

def permutations : Nat → List Int → List (List Int)
  | 0, _ => [[]]
  | k+1, xs => xs.flatMap (fun x => (permutations k (xs.erase x)).map (fun t => x::t))

theorem generated (xs ys : List Int) (permuted : xs.Perm ys) :
    xs ∈ permutations xs.length ys := by
  induction xs generalizing ys with
  | nil => simp [permutations]
  | cons x xs ih =>
    obtain ⟨mem,tail⟩ := List.cons_perm_iff_perm_erase.mp permuted
    apply List.mem_flatMap.mpr
    exact ⟨x,mem,List.mem_map.mpr ⟨xs,ih _ tail,rfl⟩⟩

def digit (r : Row) (i j : Nat) : Nat :=
  r.word / 8^(i*(2*r.n-i-1)/2 + (j-i-1)) % 8

def grounded (r : Row) (p : Probe) : Bool :=
  match p.sites with
  | [a,b,c,d] => decide (a<b ∧ b<c ∧ c<d ∧ d<r.n ∧
      p.labels=[digit r a b,digit r a c,digit r a d,digit r b c,digit r b d,digit r c d])
  | _ => false

def gram (a b c d e f : Int) : Int :=
  let s := a+b-d
  let t := a+c-e
  let u := b+c-f
  8*a*b*c+2*s*t*u-2*a*u*u-2*b*t*t-2*c*s*s

def passes (xs : List Int) (p : Probe) : Bool :=
  match p.labels.map (fun i => (xs[i]?).getD 0) with
  | [a,b,c,d,e,f] => gram a b c d e f == 0
  | _ => false

def acceptable (r : Row) : List (List Int) :=
  (permutations 6 fixed).filter (fun xs => r.probes.all (passes xs))

set_option maxRecDepth 60000
set_option maxHeartbeats 0

def r12_0 : Row := ⟨12,0,233142127951478089490660514652220349829877133058786077970944,[⟨[0,1,2,4],[0,0,1,2,1,4]⟩,⟨[0,1,3,5],[0,0,1,3,4,4]⟩],[[3,1,9,12,4,7]]⟩
theorem r12_0_grounded : r12_0.probes.all (grounded r12_0) = true := by decide
theorem r12_0_assignments : acceptable r12_0 = r12_0.accepted := by decide

def r12_1 : Row := ⟨12,1,7068194434844100569218902785952596169886854756951398552064,[⟨[0,1,2,4],[0,0,1,2,1,4]⟩,⟨[0,1,3,5],[0,0,1,3,4,4]⟩],[[3,1,9,12,4,7]]⟩
theorem r12_1_grounded : r12_1.probes.all (grounded r12_1) = true := by decide
theorem r12_1_assignments : acceptable r12_1 = r12_1.accepted := by decide

def r12_2 : Row := ⟨12,2,114893403970060131550735057475738126313306098677624292835392,[⟨[0,1,2,6],[0,0,2,5,3,0]⟩,⟨[0,1,2,3],[0,0,1,5,4,4]⟩],[[7,9,3,1,4,12]]⟩
theorem r12_2_grounded : r12_2.probes.all (grounded r12_2) = true := by decide
theorem r12_2_assignments : acceptable r12_2 = r12_2.accepted := by decide

def r12_3 : Row := ⟨12,3,277524495290387140819780236411372617278132249225718318043200,[⟨[0,1,3,4],[0,1,0,4,1,3]⟩,⟨[0,1,2,6],[0,0,2,0,3,5]⟩],[]⟩
theorem r12_3_grounded : r12_3.probes.all (grounded r12_3) = true := by decide
theorem r12_3_assignments : acceptable r12_3 = r12_3.accepted := by decide

def r12_4 : Row := ⟨12,4,57304992257372798741535010890275880467803092099629224632896,[⟨[0,1,2,3],[0,0,1,4,1,3]⟩,⟨[0,1,2,7],[0,0,3,4,2,3]⟩],[[3,1,4,7,9,12]]⟩
theorem r12_4_grounded : r12_4.probes.all (grounded r12_4) = true := by decide
theorem r12_4_assignments : acceptable r12_4 = r12_4.accepted := by decide

def r12_5 : Row := ⟨12,5,266314448005513110632409581122966888934910525862995701867072,[⟨[0,1,3,4],[0,1,1,2,4,5]⟩,⟨[0,1,2,7],[0,0,3,0,3,3]⟩],[]⟩
theorem r12_5_grounded : r12_5.probes.all (grounded r12_5) = true := by decide
theorem r12_5_assignments : acceptable r12_5 = r12_5.accepted := by decide

def r12_6 : Row := ⟨12,6,32432525330633787209150025273311397168372851567981413343808,[⟨[0,1,2,3],[0,0,1,1,2,5]⟩,⟨[0,1,2,5],[0,0,2,1,5,3]⟩],[]⟩
theorem r12_6_grounded : r12_6.probes.all (grounded r12_6) = true := by decide
theorem r12_6_assignments : acceptable r12_6 = r12_6.accepted := by decide

def r12_7 : Row := ⟨12,7,183082967120214000976453018423619683574691539685078001852992,[⟨[0,1,2,3],[0,0,1,1,2,5]⟩,⟨[0,1,2,5],[0,0,2,1,5,3]⟩],[]⟩
theorem r12_7_grounded : r12_7.probes.all (grounded r12_7) = true := by decide
theorem r12_7_assignments : acceptable r12_7 = r12_7.accepted := by decide

def r12_8 : Row := ⟨12,8,28486278694088444732495722988162509444086336250936176779840,[⟨[0,1,3,9],[0,1,4,3,4,4]⟩],[]⟩
theorem r12_8_grounded : r12_8.probes.all (grounded r12_8) = true := by decide
theorem r12_8_assignments : acceptable r12_8 = r12_8.accepted := by decide

def r12_9 : Row := ⟨12,9,269960776705672110622190099634727415671375380426794222854720,[⟨[0,1,2,6],[0,0,3,1,5,4]⟩,⟨[0,1,7,8],[0,3,4,4,4,5]⟩],[[3,9,12,4,7,1]]⟩
theorem r12_9_grounded : r12_9.probes.all (grounded r12_9) = true := by decide
theorem r12_9_assignments : acceptable r12_9 = r12_9.accepted := by decide

def r12_10 : Row := ⟨12,10,57626919300220108000898753954447739932747512879551269876800,[⟨[0,1,3,7],[0,1,3,2,2,3]⟩,⟨[0,1,5,10],[0,3,2,1,5,2]⟩],[]⟩
theorem r12_10_grounded : r12_10.probes.all (grounded r12_10) = true := by decide
theorem r12_10_assignments : acceptable r12_10 = r12_10.accepted := by decide

def r12_11 : Row := ⟨12,11,19826664539070131752631250265851777658896968589287822799936,[⟨[0,1,2,3],[0,0,1,4,1,2]⟩,⟨[0,2,4,11],[0,2,2,2,5,0]⟩],[]⟩
theorem r12_11_grounded : r12_11.probes.all (grounded r12_11) = true := by decide
theorem r12_11_assignments : acceptable r12_11 = r12_11.accepted := by decide

def r12_12 : Row := ⟨12,12,278586433954976967591616697685641235224509195023131849339968,[⟨[0,1,2,4],[0,0,2,1,3,4]⟩,⟨[0,1,4,7],[0,2,4,3,2,0]⟩],[]⟩
theorem r12_12_grounded : r12_12.probes.all (grounded r12_12) = true := by decide
theorem r12_12_assignments : acceptable r12_12 = r12_12.accepted := by decide

def r12_13 : Row := ⟨12,13,254623015858083744418587238998769092747720082412810695189576,[⟨[0,1,4,5],[0,2,2,2,2,0]⟩],[]⟩
theorem r12_13_grounded : r12_13.probes.all (grounded r12_13) = true := by decide
theorem r12_13_assignments : acceptable r12_13 = r12_13.accepted := by decide

def r12_14 : Row := ⟨12,14,236477941975158044305860851144584408404281972968426445025416,[⟨[0,1,2,9],[0,1,5,1,5,5]⟩],[]⟩
theorem r12_14_grounded : r12_14.probes.all (grounded r12_14) = true := by decide
theorem r12_14_assignments : acceptable r12_14 = r12_14.accepted := by decide

def r13_0 : Row := ⟨13,0,17481104983584574186827277564333198864240189772488210277942544553742848,[⟨[0,1,2,4],[0,0,1,2,1,4]⟩,⟨[0,1,3,5],[0,0,1,3,4,4]⟩],[[3,1,9,12,4,7]]⟩
theorem r13_0_grounded : r13_0.probes.all (grounded r13_0) = true := by decide
theorem r13_0_assignments : acceptable r13_0 = r13_0.accepted := by decide

def r13_1 : Row := ⟨13,1,30768374290079373291504606938789421191324857571732865452409839526464,[⟨[0,1,3,9],[0,1,4,3,4,4]⟩],[]⟩
theorem r13_1_grounded : r13_1.probes.all (grounded r13_1) = true := by decide
theorem r13_1_assignments : acceptable r13_1 = r13_1.accepted := by decide

def r13_2 : Row := ⟨13,2,16233627158525121385332838990194696299149828714729364983774745690453056,[⟨[0,1,2,4],[0,0,2,1,3,4]⟩,⟨[0,1,4,7],[0,2,4,3,2,0]⟩],[]⟩
theorem r13_2_grounded : r13_2.probes.all (grounded r13_2) = true := by decide
theorem r13_2_assignments : acceptable r13_2 = r13_2.accepted := by decide

def rows : List Row := [r12_0,r12_1,r12_2,r12_3,r12_4,r12_5,r12_6,r12_7,r12_8,r12_9,r12_10,r12_11,r12_12,r12_13,r12_14,r13_0,r13_1,r13_2]
theorem rows_closed (r : Row) (mem : r ∈ rows) :
    r.probes.all (grounded r) = true ∧ acceptable r = r.accepted := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact ⟨r12_0_grounded,r12_0_assignments⟩
  · exact ⟨r12_1_grounded,r12_1_assignments⟩
  · exact ⟨r12_2_grounded,r12_2_assignments⟩
  · exact ⟨r12_3_grounded,r12_3_assignments⟩
  · exact ⟨r12_4_grounded,r12_4_assignments⟩
  · exact ⟨r12_5_grounded,r12_5_assignments⟩
  · exact ⟨r12_6_grounded,r12_6_assignments⟩
  · exact ⟨r12_7_grounded,r12_7_assignments⟩
  · exact ⟨r12_8_grounded,r12_8_assignments⟩
  · exact ⟨r12_9_grounded,r12_9_assignments⟩
  · exact ⟨r12_10_grounded,r12_10_assignments⟩
  · exact ⟨r12_11_grounded,r12_11_assignments⟩
  · exact ⟨r12_12_grounded,r12_12_assignments⟩
  · exact ⟨r12_13_grounded,r12_13_assignments⟩
  · exact ⟨r12_14_grounded,r12_14_assignments⟩
  · exact ⟨r13_0_grounded,r13_0_assignments⟩
  · exact ⟨r13_1_grounded,r13_1_assignments⟩
  · exact ⟨r13_2_grounded,r13_2_assignments⟩

/-- Any permutation of the six fixed values passing the indicated planar
Gram constraints is in the explicit list of surviving assignments. -/
theorem forced_assignment (r : Row) (mem : r ∈ rows) (xs : List Int)
    (chosen : xs.Perm fixed) (planar : r.probes.all (passes xs) = true) :
    xs ∈ r.accepted := by
  have list := generated xs fixed chosen
  have six : xs.length=6 := chosen.length_eq
  rw [six] at list
  have ok : xs ∈ acceptable r := List.mem_filter.mpr ⟨list,planar⟩
  rwa [(rows_closed r mem).2] at ok

end Erdos132.FixedSixPalette
#print axioms Erdos132.FixedSixPalette.rows_closed
#print axioms Erdos132.FixedSixPalette.forced_assignment
