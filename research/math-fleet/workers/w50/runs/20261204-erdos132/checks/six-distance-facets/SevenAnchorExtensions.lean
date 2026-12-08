import Init

namespace Erdos132.SevenAnchorExtensions

structure Chart where
  extra : Nat
  word : List Nat

def colour (m : Chart) (i j : Nat) : Nat :=
  let n := 7+m.extra
  let a := min i j
  let b := max i j
  m.word[a*(2*n-1-a)/2+b-a-1]?.getD 0

def extension (m : Chart) (a b c d : Nat) : List Nat :=
  let sites := [0,1,2,3,4,5,6,7+a,7+b,7+c,7+d]
  (List.range 11).flatMap (fun j => (List.range j).map
    (fun i => colour m (sites[i]?.getD 0) (sites[j]?.getD 0)))

def excluded (m : Chart) (a b c d : Nat) : Bool :=
  let rows := extension m a b c d
  let labels := rows.eraseDups
  decide (5<labels.length) || labels.any (fun c => decide (13<rows.count c))

def verified (m : Chart) : Bool :=
  (List.range m.extra).all fun a => (List.range m.extra).all fun b =>
    (List.range m.extra).all fun c => (List.range m.extra).all fun d =>
      decide (¬ (a<b ∧ b<c ∧ c<d)) || excluded m a b c d

/-- Every four-point extension of one checked seven-site chart uses at
least six colors or repeats a color on at least fourteen unordered pairs. -/
theorem no_four (m : Chart) (passed : verified m=true) {a b c d : Nat}
    (ab : a<b) (bc : b<c) (cd : c<d) (hd : d<m.extra) :
    5<(extension m a b c d).eraseDups.length ∨
      ∃ t∈(extension m a b c d).eraseDups,13<(extension m a b c d).count t := by
  have h1 := List.all_eq_true.mp passed a (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr (by omega))
  have h4 := List.all_eq_true.mp h3 d (List.mem_range.mpr hd)
  simpa [ab,bc,cd,excluded,List.any_eq_true] using h4

set_option maxHeartbeats 0
set_option maxRecDepth 150000

def chart0 : Chart := ⟨1,[0,1,2,2,1,0,3,0,1,2,2,1,3,0,1,2,2,3,0,1,2,3,0,1,3,0,3,3]⟩
theorem checked0 : verified chart0=true := by decide

def chart1 : Chart := ⟨6,[0,0,0,0,0,0,1,1,1,1,1,1,0,2,1,2,0,0,2,3,3,2,4,0,2,1,2,2,0,4,2,3,3,0,2,1,3,2,3,0,4,2,0,2,4,3,2,2,3,0,0,3,4,0,3,2,2,2,3,2,4,0,3,1,5,5,1,6,6,1,5,5,5,1,1,6,1,5]⟩
theorem checked1 : verified chart1=true := by decide

def chart2 : Chart := ⟨3,[0,1,2,3,3,2,4,0,1,0,1,2,3,3,4,1,2,0,1,2,3,4,2,3,0,1,2,4,3,3,0,1,4,3,2,0,4,2,1,4,1,0,4,4,0]⟩
theorem checked2 : verified chart2=true := by decide

def chart3 : Chart := ⟨3,[0,1,2,2,1,0,3,4,4,4,0,1,2,2,3,1,4,4,0,1,2,3,2,0,4,0,1,3,2,1,4,0,3,1,2,4,3,0,2,3,4,1,3,3,0]⟩
theorem checked3 : verified chart3=true := by decide

def chart4 : Chart := ⟨3,[0,1,2,2,1,3,4,0,3,3,1,2,2,1,4,3,0,0,3,1,2,4,2,0,0,3,1,4,2,3,0,3,4,1,1,0,4,3,2,4,0,2,4,4,1]⟩
theorem checked4 : verified chart4=true := by decide

def chart5 : Chart := ⟨3,[0,1,2,2,3,1,4,0,3,0,3,2,2,3,4,1,1,1,3,2,2,4,3,0,0,1,3,4,2,0,0,1,4,3,1,0,4,1,3,4,0,2,4,4,2]⟩
theorem checked5 : verified chart5=true := by decide

def chart6 : Chart := ⟨2,[0,1,2,3,2,1,4,0,0,1,2,3,2,4,1,0,1,2,3,4,2,0,1,2,4,3,0,1,4,2,0,4,1,4,0,4]⟩
theorem checked6 : verified chart6=true := by decide

def chart7 : Chart := ⟨1,[0,1,2,2,1,3,0,0,1,2,2,3,1,0,1,2,3,2,0,1,3,2,0,3,1,3,0,3]⟩
theorem checked7 : verified chart7=true := by decide

def chart8 : Chart := ⟨3,[0,1,0,2,3,0,0,3,3,2,2,2,0,0,2,0,1,0,0,0,0,2,2,0,2,0,1,0,1,3,1,0,4,5,6,3,1,0,3,2,1,0,0,0,0]⟩
theorem checked8 : verified chart8=true := by decide

def chart9 : Chart := ⟨0,[0,1,2,2,1,1,3,3,3,2,2,2,2,2,2,3,2,0,0,2,1]⟩
theorem checked9 : verified chart9=true := by decide

def chart10 : Chart := ⟨3,[0,1,0,0,1,1,0,1,2,2,0,3,1,0,3,0,3,0,0,0,0,1,1,0,3,0,2,2,1,0,2,0,0,2,3,1,4,5,6,2,0,3,0,0,0]⟩
theorem checked10 : verified chart10=true := by decide

def chart11 : Chart := ⟨0,[0,1,2,0,2,2,0,1,3,2,0,3,3,0,0,0,0,0,1,0,2]⟩
theorem checked11 : verified chart11=true := by decide

def chart12 : Chart := ⟨0,[0,1,2,0,0,2,0,1,0,3,2,3,3,3,0,0,0,0,3,0,1]⟩
theorem checked12 : verified chart12=true := by decide

def chart13 : Chart := ⟨0,[0,0,1,2,2,3,0,2,1,3,2,2,2,2,2,1,2,0,0,2,3]⟩
theorem checked13 : verified chart13=true := by decide

def chart14 : Chart := ⟨3,[0,1,0,1,1,2,1,2,2,1,0,3,2,1,4,5,6,3,3,1,1,3,0,1,1,1,1,3,1,3,0,1,1,2,0,2,3,1,0,0,2,1,1,1,1]⟩
theorem checked14 : verified chart14=true := by decide

def chart15 : Chart := ⟨0,[0,1,0,2,1,3,1,0,1,2,1,2,2,2,1,1,1,1,2,0,1]⟩
theorem checked15 : verified chart15=true := by decide

def chart16 : Chart := ⟨0,[0,1,1,0,0,2,0,2,0,2,2,1,3,2,0,0,0,0,1,0,2]⟩
theorem checked16 : verified chart16=true := by decide

def chart17 : Chart := ⟨3,[0,1,0,2,2,0,0,1,3,0,2,0,2,0,1,2,2,2,0,0,2,0,1,3,3,2,2,0,0,4,2,2,2,5,2,3,0,0,4,2,5,2,6,7,8]⟩
theorem checked17 : verified chart17=true := by decide

def chart18 : Chart := ⟨3,[0,1,0,2,0,2,0,0,3,0,1,2,2,0,0,0,3,0,0,2,0,2,4,2,0,0,2,2,4,2,2,2,5,0,0,5,2,1,5,2,1,5,6,7,8]⟩
theorem checked18 : verified chart18=true := by decide

def chart19 : Chart := ⟨3,[0,1,0,2,2,0,3,0,3,0,1,0,2,2,3,3,0,4,2,2,4,2,0,2,4,2,2,2,2,0,4,2,0,2,1,4,1,0,0,0,1,2,0,0,3]⟩
theorem checked19 : verified chart19=true := by decide

def chart20 : Chart := ⟨3,[0,1,1,0,2,3,0,0,3,0,1,1,0,0,2,3,3,0,1,3,2,0,3,0,0,3,0,3,0,2,0,3,3,2,0,3,4,4,3,4,3,4,3,3,4]⟩
theorem checked20 : verified chart20=true := by decide

def chart21 : Chart := ⟨8,[0,1,2,2,3,1,0,1,2,3,0,2,3,4,1,3,2,2,2,0,3,1,1,0,2,2,0,0,3,0,1,2,2,1,2,5,4,6,3,2,0,1,2,3,2,2,1,0,1,1,2,0,2,0,0,0,3,2,0,3,2,2,2,1,3,1,0,3,2,3,0,7,4,1,3,0,2,2,3,2,4,3,1,0,4,0,6,1,4,2,0,1,3,4,6,6,1,7,1,2,2,7,2,1,1]⟩
theorem checked21 : verified chart21=true := by decide

def chart22 : Chart := ⟨9,[0,1,2,2,3,0,1,1,2,3,2,2,3,4,0,1,3,2,2,0,2,3,1,1,2,3,2,0,4,0,3,0,2,1,2,1,2,4,5,5,3,3,2,0,2,1,3,2,2,0,3,1,1,2,2,2,0,0,0,0,2,0,0,3,3,2,2,2,1,3,0,1,3,2,1,3,2,3,2,3,1,1,0,0,0,6,4,3,4,0,2,5,4,0,1,6,4,2,1,0,3,0,4,5,2,1,4,6,1,2,2,2,1,1,0,5,1,1,5,6]⟩
theorem checked22 : verified chart22=true := by decide

def chart23 : Chart := ⟨7,[0,1,2,2,3,1,0,1,2,3,2,0,4,1,3,2,2,3,0,2,1,1,2,4,0,0,3,0,2,2,1,1,2,4,3,3,2,0,3,2,1,2,2,0,2,1,2,0,2,0,0,0,2,3,3,2,2,2,1,3,0,1,2,2,0,4,0,1,1,2,3,3,2,3,0,0,5,4,3,6,2,0,3,2,6,1,2,1,1,1,5]⟩
theorem checked23 : verified chart23=true := by decide

def chart24 : Chart := ⟨7,[0,1,2,2,1,0,1,2,3,3,2,3,4,1,3,2,2,0,3,1,1,2,2,2,0,0,3,1,2,2,1,2,0,4,5,3,2,1,2,3,2,2,0,0,1,1,0,2,0,0,0,2,2,0,3,3,0,6,4,2,3,0,2,2,3,2,2,3,1,0,4,0,2,1,4,2,0,1,3,4,5,3,1,6,1,0,3,2,2,1,1]⟩
theorem checked24 : verified chart24=true := by decide

def chart25 : Chart := ⟨5,[0,1,2,2,1,1,0,3,3,2,4,1,3,2,2,3,0,1,2,2,0,0,3,1,2,2,2,0,4,3,2,1,3,2,2,0,0,1,0,0,2,0,2,2,3,0,3,4,2,3,2,2,0,2,1,2,2,2,3,0,3,1,1,0,2,1]⟩
theorem checked25 : verified chart25=true := by decide

def chart26 : Chart := ⟨8,[0,1,2,2,0,1,1,2,3,3,2,1,4,0,1,3,2,0,3,2,1,1,2,2,5,0,4,0,3,2,2,1,1,2,0,4,0,3,3,2,2,3,1,2,2,0,0,0,1,2,2,0,0,0,0,2,2,1,3,3,2,3,3,2,2,3,3,0,0,0,4,0,2,1,1,2,1,6,4,2,3,7,2,5,0,1,3,3,5,2,3,1,2,1,2,0,4,2,1,6,1,1,5,2,6]⟩
theorem checked26 : verified chart26=true := by decide

def chart27 : Chart := ⟨7,[0,1,2,3,1,0,1,2,2,3,2,3,4,1,3,2,2,0,3,1,2,1,2,2,0,0,0,1,2,2,1,3,2,4,5,3,0,1,2,3,2,2,2,0,1,1,2,2,2,1,2,3,0,3,2,3,0,6,0,4,3,0,2,2,3,2,2,3,1,0,4,0,0,1,4,2,0,0,3,4,5,0,2,0,3,1,6,1,2,1,1]⟩
theorem checked27 : verified chart27=true := by decide

def chart28 : Chart := ⟨8,[0,1,2,3,0,1,1,2,2,3,4,2,5,0,1,3,2,0,3,2,1,2,1,4,2,0,5,0,0,2,2,1,1,3,2,2,5,3,3,0,2,3,1,2,2,2,1,0,1,2,2,2,2,1,2,3,1,0,2,1,2,3,3,2,2,3,3,0,0,0,5,0,0,0,1,2,1,6,0,5,6,3,2,4,0,0,6,3,4,2,0,5,2,3,3,0,1,1,2,7,1,1,1,1,6]⟩
theorem checked28 : verified chart28=true := by decide

def chart29 : Chart := ⟨9,[0,1,2,3,1,0,1,2,2,3,2,4,1,3,5,1,2,2,2,0,3,1,3,1,2,1,2,2,0,3,0,1,2,2,1,0,2,5,0,6,4,3,2,0,2,0,0,2,0,2,1,3,0,3,2,2,2,1,0,3,0,0,0,3,2,3,0,6,1,5,3,3,2,0,2,2,3,2,2,3,3,1,1,0,5,3,0,1,2,1,5,2,2,0,3,7,4,5,4,2,0,5,5,1,1,1,1,4,6,1,6,0,2,1,5,4,2,2,3,1]⟩
theorem checked29 : verified chart29=true := by decide

def chart30 : Chart := ⟨9,[0,1,2,3,0,1,1,2,2,3,2,4,1,5,0,1,2,2,0,3,2,1,3,1,2,1,2,0,5,3,0,2,2,1,1,0,2,5,0,6,3,3,2,2,0,0,0,2,0,2,1,3,3,3,2,2,2,1,0,3,0,0,0,2,1,2,3,3,2,2,3,3,1,0,0,0,5,3,0,1,2,1,2,1,6,1,5,3,3,2,2,4,2,0,3,7,4,4,2,2,0,5,5,1,2,1,1,4,1,2,6,0,1,1,5,2,4,3,7,6]⟩
theorem checked30 : verified chart30=true := by decide

def chart31 : Chart := ⟨9,[0,1,1,2,3,0,0,1,1,3,2,2,3,3,4,2,1,1,1,0,0,2,3,2,1,3,3,1,0,1,0,3,1,3,2,1,2,3,1,0,4,3,1,0,1,2,0,0,0,0,0,2,2,2,1,1,3,3,3,1,2,2,0,0,1,2,3,4,5,0,0,4,3,1,1,4,3,2,1,3,1,1,3,0,1,3,6,1,6,7,2,5,0,5,0,4,6,3,6,4,4,0,3,6,6,4,0,1,3,1,5,6,1,3,1,6,3,5,2,2]⟩
theorem checked31 : verified chart31=true := by decide

def chart32 : Chart := ⟨9,[0,1,1,2,0,3,1,1,2,2,3,3,3,0,4,2,1,1,0,2,2,3,1,3,1,3,1,4,0,1,0,1,2,2,1,3,1,3,0,4,1,3,1,1,0,0,0,0,0,0,2,2,2,2,1,1,3,3,2,2,1,0,0,3,1,1,3,2,3,1,2,1,3,0,0,5,4,4,0,0,1,3,3,1,0,0,4,4,6,3,3,6,4,0,5,3,6,1,6,5,0,6,1,6,3,4,1,6,1,3,3,1,6,1,5,2,2,7,2,5]⟩
theorem checked32 : verified chart32=true := by decide

def chart33 : Chart := ⟨10,[0,1,1,2,0,1,2,1,1,1,3,2,2,3,0,4,1,1,3,0,3,2,2,2,3,2,1,1,1,4,0,1,2,3,0,4,0,3,1,2,0,3,1,2,2,0,1,1,3,3,0,0,0,3,0,0,3,3,1,3,1,5,4,6,0,2,0,4,2,1,1,1,2,3,2,1,2,3,2,0,0,0,0,1,3,1,4,2,2,1,2,6,2,5,1,6,2,5,3,3,1,1,2,6,5,2,3,7,0,0,5,6,4,1,5,4,2,4,0,2,5,5,4,6,1,2,1,1,7,3,0,5,1,5,2,6]⟩
theorem checked33 : verified chart33=true := by decide

def chart34 : Chart := ⟨9,[0,1,1,2,2,1,0,0,2,1,3,2,3,3,4,1,1,3,1,3,0,0,2,2,2,1,1,1,0,1,2,3,0,1,3,4,0,2,0,1,0,2,0,0,1,3,1,3,3,0,3,0,1,3,0,3,5,1,1,5,0,2,4,1,1,2,2,3,2,5,4,1,0,1,1,2,1,0,0,1,4,2,0,2,4,6,3,5,3,1,2,7,1,2,1,2,2,1,0,7,1,7,5,0,3,2,7,2,4,6,5,7,3,2,1,0,3,3,2,1]⟩
theorem checked34 : verified chart34=true := by decide

def chart35 : Chart := ⟨9,[0,1,2,0,3,1,2,1,1,3,2,2,3,0,4,1,3,0,1,3,2,2,3,2,1,1,1,4,0,2,3,0,0,4,3,1,2,0,3,1,2,2,1,1,3,1,4,5,0,2,0,4,2,1,1,1,1,3,2,1,2,3,2,0,0,0,0,2,2,3,0,1,3,2,1,0,1,3,1,4,2,2,1,2,2,6,1,5,2,6,3,3,0,0,6,5,4,1,6,4,2,4,0,2,6,6,4,5,1,2,1,1,7,3,0,6,1,6,2,5]⟩
theorem checked35 : verified chart35=true := by decide

def chart36 : Chart := ⟨8,[0,1,2,0,2,1,1,2,1,3,2,3,3,4,1,3,0,1,3,1,2,2,2,1,1,1,0,2,3,3,0,1,4,0,2,0,1,0,2,1,0,3,0,1,5,0,2,4,1,1,3,1,1,1,2,1,2,2,1,0,2,0,2,5,4,1,0,1,1,1,0,0,1,4,2,0,2,3,3,0,3,0,1,3,6,1,6,5,0,3,2,6,2,4,7,5,6,3,2,1,0,3,3,2,1]⟩
theorem checked36 : verified chart36=true := by decide

def chart37 : Chart := ⟨8,[0,1,2,3,2,1,1,0,0,2,3,2,3,4,1,3,1,1,3,1,0,0,2,2,1,1,0,2,0,3,0,1,1,3,4,2,0,1,2,1,0,3,0,5,1,1,0,2,4,1,1,0,1,2,1,0,3,0,3,1,2,0,2,3,2,4,1,0,1,1,2,1,0,1,4,2,2,3,1,3,0,3,0,3,4,6,5,3,1,7,1,1,2,2,0,1,7,5,3,5,7,2,1,3,2]⟩
theorem checked37 : verified chart37=true := by decide

def chart38 : Chart := ⟨9,[0,0,1,2,1,0,1,2,2,3,3,3,3,1,4,0,1,3,2,3,3,0,1,0,0,1,2,4,1,3,0,3,0,2,3,3,0,2,2,0,2,2,0,3,2,1,4,3,2,5,1,0,0,0,0,3,3,2,2,0,1,1,0,3,0,1,0,3,4,0,1,5,2,1,0,4,1,0,2,1,0,0,3,1,0,5,0,2,6,1,7,2,7,0,0,5,1,5,1,1,5,0,0,0,1,3,4,3,1,3,7,4,6,7,3,2,7,0,3,2]⟩
theorem checked38 : verified chart38=true := by decide

def chart39 : Chart := ⟨8,[0,0,1,2,0,1,0,0,0,2,2,3,3,3,0,3,1,1,2,0,2,2,0,3,2,3,4,2,0,2,0,2,0,1,0,1,1,2,1,0,2,1,4,0,3,3,0,5,2,0,1,0,3,0,3,2,2,3,0,0,3,2,0,0,3,0,5,4,3,3,2,4,0,3,2,0,2,1,0,1,3,3,6,5,2,1,0,4,1,2,3,1,6,5,6,4,0,1,3,7,3,1,3,6,0]⟩
theorem checked39 : verified chart39=true := by decide

def chart40 : Chart := ⟨10,[0,0,1,0,0,1,0,0,2,3,3,3,3,3,3,2,0,2,3,1,3,0,3,2,0,0,1,1,2,2,4,3,0,3,0,3,1,3,0,1,0,2,1,2,1,0,3,1,4,2,3,2,5,0,5,0,2,0,0,3,1,3,1,1,2,0,2,0,1,3,2,3,0,4,2,2,1,1,0,0,2,2,4,0,0,2,0,5,2,5,3,0,6,1,0,2,0,2,1,5,5,2,1,2,0,1,0,6,1,5,0,7,2,8,0,3,3,4,4,6,2,4,3,6,4,8,6,3,4,0,4,3,7,3,1,5]⟩
theorem checked40 : verified chart40=true := by decide

def chart41 : Chart := ⟨3,[0,0,1,2,2,3,1,4,3,1,0,1,3,0,0,2,2,0,3,1,2,2,2,0,0,0,1,3,1,1,1,0,2,0,2,2,5,0,0,1,3,4,6,6,3]⟩
theorem checked41 : verified chart41=true := by decide

def chart42 : Chart := ⟨4,[0,0,0,1,1,1,1,0,0,2,0,1,1,3,2,3,1,4,3,1,3,2,3,1,4,1,5,1,0,0,1,0,0,2,1,3,6,3,0,0,0,3,1,4,3,1,4,1,5,0,3,7,8,6,9]⟩
theorem checked42 : verified chart42=true := by decide

def chart43 : Chart := ⟨4,[0,0,0,0,1,1,1,2,2,3,0,1,2,2,4,0,5,1,1,2,2,0,2,2,2,4,0,0,4,2,0,5,1,1,2,0,2,2,4,0,1,5,0,6,0,5,0,6,0,7,3,2,8,1,9]⟩
theorem checked43 : verified chart43=true := by decide

def charts := [chart0,chart1,chart2,chart3,chart4,chart5,chart6,chart7,chart8,chart9,chart10,chart11,chart12,chart13,chart14,chart15,chart16,chart17,chart18,chart19,chart20,chart21,chart22,chart23,chart24,chart25,chart26,chart27,chart28,chart29,chart30,chart31,chart32,chart33,chart34,chart35,chart36,chart37,chart38,chart39,chart40,chart41,chart42,chart43]

theorem all_44 : charts.length=44 ∧ charts.all verified=true := by
  simp [charts,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,checked35,checked36,checked37,checked38,checked39,checked40,checked41,checked42,checked43]

end Erdos132.SevenAnchorExtensions
#print axioms Erdos132.SevenAnchorExtensions.no_four
#print axioms Erdos132.SevenAnchorExtensions.all_44
