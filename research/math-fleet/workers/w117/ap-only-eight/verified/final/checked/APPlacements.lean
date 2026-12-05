import APWindow

namespace GreenAPWindow

private theorem transferRow {a b : List Nat} {f : Nat → Bool}
    (he : a.all (fun x => decide (x ∈ b)) = true)
    (ha : ¬ ∀ x ∈ a, f x = true) : ¬ ∀ x ∈ b, f x = true := by
  intro hb
  apply ha
  intro x hx
  exact hb x (of_decide_eq_true (List.all_eq_true.mp he x hx))

def AllExcluded (f : Nat → Bool) : List (List Nat) → Prop
  | [] => True
  | r :: rs => (¬ ∀ x ∈ r, f x = true) ∧ AllExcluded f rs

theorem excluded_member {f : Nat → Bool} {r : List Nat} {rs : List (List Nat)}
    (all : AllExcluded f rs) (h : r ∈ rs) : ¬ ∀ x ∈ r, f x = true := by
  induction rs with
  | nil => simp at h
  | cons s ss ih =>
    rcases List.mem_cons.mp h with eq | h'
    · exact eq.symm ▸ all.1
    · exact ih all.2 h'

def cells00 : List Nat := [14,27,46,71,72,85,106,110]
theorem exclude00 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells00, f x = true :=
  transferRow (a := templateCells.map (fun x => 0+(255-x))) (b := cells00)
    (by decide +kernel) (backward_exclusion k (b := 0) (by decide) hr hp)

def cells01 : List Nat := [15,28,47,72,73,86,107,111]
theorem exclude01 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells01, f x = true :=
  transferRow (a := templateCells.map (fun x => 1+(255-x))) (b := cells01)
    (by decide +kernel) (backward_exclusion k (b := 1) (by decide) hr hp)

def cells02 : List Nat := [16,29,48,73,74,87,108,112]
theorem exclude02 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells02, f x = true :=
  transferRow (a := templateCells.map (fun x => 2+(255-x))) (b := cells02)
    (by decide +kernel) (backward_exclusion k (b := 2) (by decide) hr hp)

def cells03 : List Nat := [17,30,49,74,75,88,109,113]
theorem exclude03 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells03, f x = true :=
  transferRow (a := templateCells.map (fun x => 3+(255-x))) (b := cells03)
    (by decide +kernel) (backward_exclusion k (b := 3) (by decide) hr hp)

def cells04 : List Nat := [18,31,50,75,76,89,110,114]
theorem exclude04 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells04, f x = true :=
  transferRow (a := templateCells.map (fun x => 4+(255-x))) (b := cells04)
    (by decide +kernel) (backward_exclusion k (b := 4) (by decide) hr hp)

def cells05 : List Nat := [19,32,51,76,77,90,111,115]
theorem exclude05 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells05, f x = true :=
  transferRow (a := templateCells.map (fun x => 5+(255-x))) (b := cells05)
    (by decide +kernel) (backward_exclusion k (b := 5) (by decide) hr hp)

def cells06 : List Nat := [20,33,52,77,78,91,112,116]
theorem exclude06 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells06, f x = true :=
  transferRow (a := templateCells.map (fun x => 6+(255-x))) (b := cells06)
    (by decide +kernel) (backward_exclusion k (b := 6) (by decide) hr hp)

def cells07 : List Nat := [21,34,53,78,79,92,113,117]
theorem exclude07 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells07, f x = true :=
  transferRow (a := templateCells.map (fun x => 7+(255-x))) (b := cells07)
    (by decide +kernel) (backward_exclusion k (b := 7) (by decide) hr hp)

def cells08 : List Nat := [22,35,54,79,80,93,114,118]
theorem exclude08 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells08, f x = true :=
  transferRow (a := templateCells.map (fun x => 8+(255-x))) (b := cells08)
    (by decide +kernel) (backward_exclusion k (b := 8) (by decide) hr hp)

def cells09 : List Nat := [23,36,55,80,81,94,115,119]
theorem exclude09 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells09, f x = true :=
  transferRow (a := templateCells.map (fun x => 9+(255-x))) (b := cells09)
    (by decide +kernel) (backward_exclusion k (b := 9) (by decide) hr hp)

def cells10 : List Nat := [24,37,56,81,82,95,116,120]
theorem exclude10 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells10, f x = true :=
  transferRow (a := templateCells.map (fun x => 10+(255-x))) (b := cells10)
    (by decide +kernel) (backward_exclusion k (b := 10) (by decide) hr hp)

def cells11 : List Nat := [25,38,57,82,83,96,117,121]
theorem exclude11 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells11, f x = true :=
  transferRow (a := templateCells.map (fun x => 11+(255-x))) (b := cells11)
    (by decide +kernel) (backward_exclusion k (b := 11) (by decide) hr hp)

def cells12 : List Nat := [26,39,58,83,84,97,118,122]
theorem exclude12 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells12, f x = true :=
  transferRow (a := templateCells.map (fun x => 12+(255-x))) (b := cells12)
    (by decide +kernel) (backward_exclusion k (b := 12) (by decide) hr hp)

def cells13 : List Nat := [27,40,59,84,85,98,119,123]
theorem exclude13 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells13, f x = true :=
  transferRow (a := templateCells.map (fun x => 13+(255-x))) (b := cells13)
    (by decide +kernel) (backward_exclusion k (b := 13) (by decide) hr hp)

def cells14 : List Nat := [28,41,60,85,86,99,120,124]
theorem exclude14 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells14, f x = true :=
  transferRow (a := templateCells.map (fun x => 14+(255-x))) (b := cells14)
    (by decide +kernel) (backward_exclusion k (b := 14) (by decide) hr hp)

def cells15 : List Nat := [29,42,61,86,87,100,121,125]
theorem exclude15 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells15, f x = true :=
  transferRow (a := templateCells.map (fun x => 15+(255-x))) (b := cells15)
    (by decide +kernel) (backward_exclusion k (b := 15) (by decide) hr hp)

def cells16 : List Nat := [30,43,62,87,88,101,122,126]
theorem exclude16 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells16, f x = true :=
  transferRow (a := templateCells.map (fun x => 16+(255-x))) (b := cells16)
    (by decide +kernel) (backward_exclusion k (b := 16) (by decide) hr hp)

def cells17 : List Nat := [31,44,63,88,89,102,123,127]
theorem exclude17 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells17, f x = true :=
  transferRow (a := templateCells.map (fun x => 17+(255-x))) (b := cells17)
    (by decide +kernel) (backward_exclusion k (b := 17) (by decide) hr hp)

def cells18 : List Nat := [32,45,64,89,90,103,124,128]
theorem exclude18 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells18, f x = true :=
  transferRow (a := templateCells.map (fun x => 18+(255-x))) (b := cells18)
    (by decide +kernel) (backward_exclusion k (b := 18) (by decide) hr hp)

def cells19 : List Nat := [33,46,65,90,91,104,125,129]
theorem exclude19 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells19, f x = true :=
  transferRow (a := templateCells.map (fun x => 19+(255-x))) (b := cells19)
    (by decide +kernel) (backward_exclusion k (b := 19) (by decide) hr hp)

def cells20 : List Nat := [34,47,66,91,92,105,126,130]
theorem exclude20 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells20, f x = true :=
  transferRow (a := templateCells.map (fun x => 20+(255-x))) (b := cells20)
    (by decide +kernel) (backward_exclusion k (b := 20) (by decide) hr hp)

def cells21 : List Nat := [35,48,67,92,93,106,127,131]
theorem exclude21 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells21, f x = true :=
  transferRow (a := templateCells.map (fun x => 21+(255-x))) (b := cells21)
    (by decide +kernel) (backward_exclusion k (b := 21) (by decide) hr hp)

def cells22 : List Nat := [36,49,68,93,94,107,128,132]
theorem exclude22 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells22, f x = true :=
  transferRow (a := templateCells.map (fun x => 22+(255-x))) (b := cells22)
    (by decide +kernel) (backward_exclusion k (b := 22) (by decide) hr hp)

def cells23 : List Nat := [145,149,170,183,184,209,228,241]
theorem exclude23 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells23, f x = true :=
  transferRow (a := templateCells.map (fun x => 0+x)) (b := cells23)
    (by decide +kernel) (forward_exclusion k (b := 0) (by decide) hr hp)

def cells24 : List Nat := [146,150,171,184,185,210,229,242]
theorem exclude24 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells24, f x = true :=
  transferRow (a := templateCells.map (fun x => 1+x)) (b := cells24)
    (by decide +kernel) (forward_exclusion k (b := 1) (by decide) hr hp)

def cells25 : List Nat := [147,151,172,185,186,211,230,243]
theorem exclude25 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells25, f x = true :=
  transferRow (a := templateCells.map (fun x => 2+x)) (b := cells25)
    (by decide +kernel) (forward_exclusion k (b := 2) (by decide) hr hp)

def cells26 : List Nat := [148,152,173,186,187,212,231,244]
theorem exclude26 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells26, f x = true :=
  transferRow (a := templateCells.map (fun x => 3+x)) (b := cells26)
    (by decide +kernel) (forward_exclusion k (b := 3) (by decide) hr hp)

def cells27 : List Nat := [149,153,174,187,188,213,232,245]
theorem exclude27 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells27, f x = true :=
  transferRow (a := templateCells.map (fun x => 4+x)) (b := cells27)
    (by decide +kernel) (forward_exclusion k (b := 4) (by decide) hr hp)

def cells28 : List Nat := [150,154,175,188,189,214,233,246]
theorem exclude28 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells28, f x = true :=
  transferRow (a := templateCells.map (fun x => 5+x)) (b := cells28)
    (by decide +kernel) (forward_exclusion k (b := 5) (by decide) hr hp)

def cells29 : List Nat := [151,155,176,189,190,215,234,247]
theorem exclude29 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells29, f x = true :=
  transferRow (a := templateCells.map (fun x => 6+x)) (b := cells29)
    (by decide +kernel) (forward_exclusion k (b := 6) (by decide) hr hp)

def cells30 : List Nat := [152,156,177,190,191,216,235,248]
theorem exclude30 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells30, f x = true :=
  transferRow (a := templateCells.map (fun x => 7+x)) (b := cells30)
    (by decide +kernel) (forward_exclusion k (b := 7) (by decide) hr hp)

def cells31 : List Nat := [153,157,178,191,192,217,236,249]
theorem exclude31 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells31, f x = true :=
  transferRow (a := templateCells.map (fun x => 8+x)) (b := cells31)
    (by decide +kernel) (forward_exclusion k (b := 8) (by decide) hr hp)

def cells32 : List Nat := [154,158,179,192,193,218,237,250]
theorem exclude32 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells32, f x = true :=
  transferRow (a := templateCells.map (fun x => 9+x)) (b := cells32)
    (by decide +kernel) (forward_exclusion k (b := 9) (by decide) hr hp)

def cells33 : List Nat := [155,159,180,193,194,219,238,251]
theorem exclude33 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells33, f x = true :=
  transferRow (a := templateCells.map (fun x => 10+x)) (b := cells33)
    (by decide +kernel) (forward_exclusion k (b := 10) (by decide) hr hp)

def cells34 : List Nat := [156,160,181,194,195,220,239,252]
theorem exclude34 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells34, f x = true :=
  transferRow (a := templateCells.map (fun x => 11+x)) (b := cells34)
    (by decide +kernel) (forward_exclusion k (b := 11) (by decide) hr hp)

def cells35 : List Nat := [157,161,182,195,196,221,240,253]
theorem exclude35 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells35, f x = true :=
  transferRow (a := templateCells.map (fun x => 12+x)) (b := cells35)
    (by decide +kernel) (forward_exclusion k (b := 12) (by decide) hr hp)

def cells36 : List Nat := [158,162,183,196,197,222,241,254]
theorem exclude36 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells36, f x = true :=
  transferRow (a := templateCells.map (fun x => 13+x)) (b := cells36)
    (by decide +kernel) (forward_exclusion k (b := 13) (by decide) hr hp)

def cells37 : List Nat := [159,163,184,197,198,223,242,255]
theorem exclude37 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells37, f x = true :=
  transferRow (a := templateCells.map (fun x => 14+x)) (b := cells37)
    (by decide +kernel) (forward_exclusion k (b := 14) (by decide) hr hp)

def cells38 : List Nat := [160,164,185,198,199,224,243,256]
theorem exclude38 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells38, f x = true :=
  transferRow (a := templateCells.map (fun x => 15+x)) (b := cells38)
    (by decide +kernel) (forward_exclusion k (b := 15) (by decide) hr hp)

def cells39 : List Nat := [161,165,186,199,200,225,244,257]
theorem exclude39 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells39, f x = true :=
  transferRow (a := templateCells.map (fun x => 16+x)) (b := cells39)
    (by decide +kernel) (forward_exclusion k (b := 16) (by decide) hr hp)

def cells40 : List Nat := [162,166,187,200,201,226,245,258]
theorem exclude40 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells40, f x = true :=
  transferRow (a := templateCells.map (fun x => 17+x)) (b := cells40)
    (by decide +kernel) (forward_exclusion k (b := 17) (by decide) hr hp)

def cells41 : List Nat := [163,167,188,201,202,227,246,259]
theorem exclude41 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells41, f x = true :=
  transferRow (a := templateCells.map (fun x => 18+x)) (b := cells41)
    (by decide +kernel) (forward_exclusion k (b := 18) (by decide) hr hp)

def cells42 : List Nat := [164,168,189,202,203,228,247,260]
theorem exclude42 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells42, f x = true :=
  transferRow (a := templateCells.map (fun x => 19+x)) (b := cells42)
    (by decide +kernel) (forward_exclusion k (b := 19) (by decide) hr hp)

def cells43 : List Nat := [165,169,190,203,204,229,248,261]
theorem exclude43 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells43, f x = true :=
  transferRow (a := templateCells.map (fun x => 20+x)) (b := cells43)
    (by decide +kernel) (forward_exclusion k (b := 20) (by decide) hr hp)

def cells44 : List Nat := [166,170,191,204,205,230,249,262]
theorem exclude44 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells44, f x = true :=
  transferRow (a := templateCells.map (fun x => 21+x)) (b := cells44)
    (by decide +kernel) (forward_exclusion k (b := 21) (by decide) hr hp)

def cells45 : List Nat := [167,171,192,205,206,231,250,263]
theorem exclude45 (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ x ∈ cells45, f x = true :=
  transferRow (a := templateCells.map (fun x => 22+x)) (b := cells45)
    (by decide +kernel) (forward_exclusion k (b := 22) (by decide) hr hp)

def placements : List (List Nat) := [cells00,cells01,cells02,cells03,cells04,cells05,cells06,cells07,cells08,cells09,cells10,cells11,cells12,cells13,cells14,cells15,cells16,cells17,cells18,cells19,cells20,cells21,cells22,cells23,cells24,cells25,cells26,cells27,cells28,cells29,cells30,cells31,cells32,cells33,cells34,cells35,cells36,cells37,cells38,cells39,cells40,cells41,cells42,cells43,cells44,cells45]
theorem all46_given_template (k : TemplateExcluded) {f : Nat → Bool} (hr : RedFree 278 f) (hp : BlueFree 278 f) : AllExcluded f placements :=
  ⟨exclude00 k hr hp,exclude01 k hr hp,exclude02 k hr hp,exclude03 k hr hp,exclude04 k hr hp,exclude05 k hr hp,exclude06 k hr hp,exclude07 k hr hp,exclude08 k hr hp,exclude09 k hr hp,exclude10 k hr hp,exclude11 k hr hp,exclude12 k hr hp,exclude13 k hr hp,exclude14 k hr hp,exclude15 k hr hp,exclude16 k hr hp,exclude17 k hr hp,exclude18 k hr hp,exclude19 k hr hp,exclude20 k hr hp,exclude21 k hr hp,exclude22 k hr hp,exclude23 k hr hp,exclude24 k hr hp,exclude25 k hr hp,exclude26 k hr hp,exclude27 k hr hp,exclude28 k hr hp,exclude29 k hr hp,exclude30 k hr hp,exclude31 k hr hp,exclude32 k hr hp,exclude33 k hr hp,exclude34 k hr hp,exclude35 k hr hp,exclude36 k hr hp,exclude37 k hr hp,exclude38 k hr hp,exclude39 k hr hp,exclude40 k hr hp,exclude41 k hr hp,exclude42 k hr hp,exclude43 k hr hp,exclude44 k hr hp,exclude45 k hr hp,trivial⟩
end GreenAPWindow
#print axioms GreenAPWindow.all46_given_template
