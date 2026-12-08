import Init

namespace OMA.E107ReachBridge
abbrev Point := Fin 16
abbrev Table := Point → Point → Point → Bool

def Packet (x y z w : Bool) : Prop :=
  (x = y ∧ y = z) ∨ (x = y ∧ z = w) ∨ (y = z ∧ z = w)

def Quad (h : Table) (s : Bool) (a c d : Point) : Prop :=
  ∃ b, a < b ∧ b < c ∧ c < d ∧ h a b c = s ∧ h b c d = s

def Five (h : Table) (s : Bool) (a d e : Point) : Prop :=
  ∃ b c, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = s ∧ h b c d = s ∧ h c d e = s

def Six (h : Table) (s : Bool) (a e f : Point) : Prop :=
  ∃ b c d, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = s ∧ h b c d = s ∧ h c d e = s ∧ h d e f = s

structure Laws (h : Table) : Prop where
  packet {a b c d : Point} : a < b → b < c → c < d →
    Packet (h a b c) (h a b d) (h a c d) (h b c d)
  noPos {a d e : Point} : Five h true a d e → False
  noNeg {a e f : Point} : Six h false a e f → False
  apart44 {a c d z : Point} : Quad h true a c z → Quad h false a d z → False
  apart35 {a b d z : Point} : a < b → b < z → h a b z = true → Five h false a d z → False
  central : h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false

def WordFits (v : Table) (w : Nat) : Prop :=
  ∀ i : Fin 14, v (Fin.ofNat 16 i.val) (Fin.ofNat 16 (i.val+1))
    (Fin.ofNat 16 (i.val+2)) = w.testBit i.val

def WordExcluded (w : Nat) : Prop := ∀ v : Table, Laws v → WordFits v w → False

private theorem packet0p {a b c d : Bool} (H : Packet a b c d)
    (p : b = false) (q : c = true) (r : d = false) : False := by
  rcases H with H | H | H <;> simp_all

private theorem packet0m {a b c d : Bool} (H : Packet a b c d)
    (p : b = true) (q : c = false) (r : d = true) : False := by
  rcases H with H | H | H <;> simp_all

private theorem packet1p {a b c d : Bool} (H : Packet a b c d)
    (p : a = false) (q : c = true) (r : d = false) : False := by
  rcases H with H | H | H <;> simp_all

private theorem packet1m {a b c d : Bool} (H : Packet a b c d)
    (p : a = true) (q : c = false) (r : d = true) : False := by
  rcases H with H | H | H <;> simp_all

private theorem packet2p {a b c d : Bool} (H : Packet a b c d)
    (p : a = false) (q : b = true) (r : d = false) : False := by
  rcases H with H | H | H <;> simp_all

private theorem packet2m {a b c d : Bool} (H : Packet a b c d)
    (p : a = true) (q : b = false) (r : d = true) : False := by
  rcases H with H | H | H <;> simp_all

private theorem packet3p {a b c d : Bool} (H : Packet a b c d)
    (p : a = false) (q : b = true) (r : c = false) : False := by
  rcases H with H | H | H <;> simp_all

private theorem packet3m {a b c d : Bool} (H : Packet a b c d)
    (p : a = true) (q : b = false) (r : c = true) : False := by
  rcases H with H | H | H <;> simp_all

private theorem obstruction0 {v : Table} (L : Laws v)
    (s0 : v 3 4 5 = true) (s1 : v 4 5 6 = true) (s2 : v 8 9 10 = false) (s3 : v 9 10 11 = false) : False := by
  have t0 : v 5 6 8 = false := by
    cases alt : v 5 6 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=6) (e:=8) ⟨4,5,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  exact L.noNeg (a:=5) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t0,L.central.2.2.1,s2,s3⟩

private theorem case15 : WordExcluded 1112 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case16 : WordExcluded 1113 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case17 : WordExcluded 1114 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case18 : WordExcluded 1115 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case195 : WordExcluded 3160 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case196 : WordExcluded 3161 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case197 : WordExcluded 3162 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case198 : WordExcluded 3163 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case345 : WordExcluded 5208 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case346 : WordExcluded 5209 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case347 : WordExcluded 5210 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case348 : WordExcluded 5211 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case585 : WordExcluded 9304 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case586 : WordExcluded 9305 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case587 : WordExcluded 9306 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case588 : WordExcluded 9307 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case765 : WordExcluded 11352 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case766 : WordExcluded 11353 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case767 : WordExcluded 11354 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case768 : WordExcluded 11355 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case915 : WordExcluded 13400 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case916 : WordExcluded 13401 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case917 : WordExcluded 13402 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem case918 : WordExcluded 13403 := by
  intro v L fits
  exact obstruction0 L (fits 3) (fits 4) (fits 8) (fits 9)

private theorem obstruction1 {v : Table} (L : Laws v)
    (s0 : v 5 6 7 = true) (s1 : v 9 10 11 = false) (s2 : v 10 11 12 = false) (s3 : v 11 12 13 = false) : False := by
  have t0 : v 7 9 10 = false := by
    cases alt : v 7 9 10 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=9) (e:=10) ⟨6,7,(by decide),(by decide),(by decide),(by decide),s0,L.central.2.1,alt⟩)
  exact L.noNeg (a:=7) (e:=12) (f:=13) ⟨9,10,11,(by decide),(by decide),(by decide),(by decide),(by decide),t0,s1,s2,s3⟩

private theorem case259 : WordExcluded 4450 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case260 : WordExcluded 4451 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case261 : WordExcluded 4452 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case262 : WordExcluded 4453 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case263 : WordExcluded 4454 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case264 : WordExcluded 4456 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case265 : WordExcluded 4457 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case266 : WordExcluded 4458 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case267 : WordExcluded 4459 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case268 : WordExcluded 4460 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case269 : WordExcluded 4461 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case829 : WordExcluded 12642 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case830 : WordExcluded 12643 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case831 : WordExcluded 12644 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case832 : WordExcluded 12645 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case833 : WordExcluded 12646 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case834 : WordExcluded 12648 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case835 : WordExcluded 12649 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case836 : WordExcluded 12650 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case837 : WordExcluded 12651 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case838 : WordExcluded 12652 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem case839 : WordExcluded 12653 := by
  intro v L fits
  exact obstruction1 L (fits 5) (fits 9) (fits 10) (fits 11)

private theorem obstruction2 {v : Table} (L : Laws v)
    (s0 : v 3 4 5 = false) (s1 : v 4 5 6 = false) (s2 : v 5 6 7 = false) (s3 : v 8 9 10 = false) (s4 : v 9 10 11 = false) : False := by
  have t0 : v 6 7 11 = true := by
    cases alt : v 6 7 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=7) (f:=11) ⟨4,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  exact L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) t0 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s3,s4⟩

private theorem case0 : WordExcluded 1092 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case1 : WordExcluded 1093 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case2 : WordExcluded 1094 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case180 : WordExcluded 3140 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case181 : WordExcluded 3141 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case182 : WordExcluded 3142 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case330 : WordExcluded 5188 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case331 : WordExcluded 5189 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case332 : WordExcluded 5190 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case570 : WordExcluded 9284 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case571 : WordExcluded 9285 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case572 : WordExcluded 9286 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case750 : WordExcluded 11332 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case751 : WordExcluded 11333 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case752 : WordExcluded 11334 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case900 : WordExcluded 13380 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case901 : WordExcluded 13381 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case902 : WordExcluded 13382 := by
  intro v L fits
  exact obstruction2 L (fits 3) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem obstruction3 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = false) (s1 : v 1 2 3 = false) (s2 : v 2 3 4 = false) (s3 : v 4 5 6 = false) (s4 : v 5 6 7 = false) (s5 : v 8 9 10 = false) (s6 : v 9 10 11 = false) : False := by
  have t0 : v 3 4 11 = true := by
    cases alt : v 3 4 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=4) (f:=11) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t1 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),s3,alt,L.central.2.2.1,s5⟩)
  have t2 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s5,s6⟩)
  have t3 : v 3 5 6 = true := by
    cases alt : v 3 5 6 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=4) (d:=7) (z:=11) (by decide) (by decide) t0 ⟨5,6,(by decide),(by decide),(by decide),(by decide),alt,s4,t2⟩)
  have t4 : v 2 3 5 = false := by
    cases alt : v 2 3 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,5,(by decide),(by decide),(by decide),(by decide),alt,t3,t1⟩)
  have t5 : v 0 4 5 = true := by
    cases alt : v 0 4 5 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=7) (f:=11) ⟨4,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s3,s4,t2⟩)
  exact L.apart35 (a:=0) (b:=4) (d:=3) (z:=5) (by decide) (by decide) t5 ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,t4⟩

private theorem case3 : WordExcluded 1096 := by
  intro v L fits
  exact obstruction3 L (fits 0) (fits 1) (fits 2) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case183 : WordExcluded 3144 := by
  intro v L fits
  exact obstruction3 L (fits 0) (fits 1) (fits 2) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case333 : WordExcluded 5192 := by
  intro v L fits
  exact obstruction3 L (fits 0) (fits 1) (fits 2) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case573 : WordExcluded 9288 := by
  intro v L fits
  exact obstruction3 L (fits 0) (fits 1) (fits 2) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case753 : WordExcluded 11336 := by
  intro v L fits
  exact obstruction3 L (fits 0) (fits 1) (fits 2) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem case903 : WordExcluded 13384 := by
  intro v L fits
  exact obstruction3 L (fits 0) (fits 1) (fits 2) (fits 4) (fits 5) (fits 8) (fits 9)

private theorem obstruction4 {v : Table} (L : Laws v)
    (s0 : v 1 2 3 = false) (s1 : v 2 3 4 = false) (s2 : v 3 4 5 = false) (s3 : v 5 6 7 = false) (s4 : v 8 9 10 = false) (s5 : v 9 10 11 = false) (s6 : v 11 12 13 = true) : False := by
  have t0 : v 4 5 11 = true := by
    cases alt : v 4 5 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=5) (f:=11) ⟨2,3,4,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t1 : v 4 5 12 = true := by
    cases alt : v 4 5 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=5) (f:=12) ⟨2,3,4,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t2 : v 1 7 8 = true := by
    cases alt : v 1 7 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=10) (f:=11) ⟨7,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.2,s4,s5⟩)
  have t3 : v 4 8 9 = true := by
    cases alt : v 4 8 9 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=4) (b:=5) (d:=10) (z:=11) (by decide) (by decide) t0 ⟨8,9,(by decide),(by decide),(by decide),(by decide),alt,s4,s5⟩)
  have t4 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s4,s5⟩)
  have t5 : v 3 4 8 = true := by
    cases alt : v 3 4 8 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=1) (b:=7) (d:=4) (z:=8) (by decide) (by decide) t2 ⟨2,3,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t6 : v 8 9 13 = false := by
    cases alt : v 8 9 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=9) (e:=13) ⟨4,8,(by decide),(by decide),(by decide),(by decide),t5,t3,alt⟩)
  have t7 : v 7 11 12 = false := by
    cases alt : v 7 11 12 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=7) (c:=12) (d:=9) (z:=13) ⟨11,(by decide),(by decide),(by decide),alt,s6⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.2,t6⟩)
  have t8 : v 4 6 7 = true := by
    cases alt : v 4 6 7 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=4) (b:=5) (d:=11) (z:=12) (by decide) (by decide) t1 ⟨6,7,(by decide),(by decide),(by decide),(by decide),alt,t4,t7⟩)
  have t9 : v 1 5 6 = true := by
    cases alt : v 1 5 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=11) (f:=12) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s3,t4,t7⟩)
  have t10 : v 3 4 6 = false := by
    cases alt : v 3 4 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=7) (e:=8) ⟨4,6,(by decide),(by decide),(by decide),(by decide),alt,t8,L.central.1⟩)
  exact L.apart35 (a:=1) (b:=5) (d:=4) (z:=6) (by decide) (by decide) t9 ⟨2,3,(by decide),(by decide),(by decide),(by decide),s0,s1,t10⟩

private theorem case189 : WordExcluded 3153 := by
  intro v L fits
  exact obstruction4 L (fits 1) (fits 2) (fits 3) (fits 5) (fits 8) (fits 9) (fits 11)

private theorem case759 : WordExcluded 11345 := by
  intro v L fits
  exact obstruction4 L (fits 1) (fits 2) (fits 3) (fits 5) (fits 8) (fits 9) (fits 11)

private theorem obstruction5 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = false) (s1 : v 1 2 3 = false) (s2 : v 2 3 4 = false) (s3 : v 8 9 10 = false) (s4 : v 9 10 11 = false) (s5 : v 11 12 13 = true) : False := by
  have t0 : v 3 4 6 = true := by
    cases alt : v 3 4 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=4) (f:=6) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t1 : v 3 4 11 = true := by
    cases alt : v 3 4 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=4) (f:=11) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t2 : v 3 4 12 = true := by
    cases alt : v 3 4 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=4) (f:=12) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t3 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=7) (e:=8) ⟨4,6,(by decide),(by decide),(by decide),(by decide),t0,alt,L.central.1⟩)
  have t4 : v 0 7 8 = true := by
    cases alt : v 0 7 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=10) (f:=11) ⟨7,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.2,s3,s4⟩)
  have t5 : v 3 8 9 = true := by
    cases alt : v 3 8 9 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=4) (d:=10) (z:=11) (by decide) (by decide) t1 ⟨8,9,(by decide),(by decide),(by decide),(by decide),alt,s3,s4⟩)
  have t6 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s3,s4⟩)
  have t7 : v 2 3 8 = true := by
    cases alt : v 2 3 8 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=0) (b:=7) (d:=3) (z:=8) (by decide) (by decide) t4 ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t8 : v 8 9 13 = false := by
    cases alt : v 8 9 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=13) ⟨3,8,(by decide),(by decide),(by decide),(by decide),t7,t5,alt⟩)
  have t9 : v 7 11 12 = false := by
    cases alt : v 7 11 12 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=7) (c:=12) (d:=9) (z:=13) ⟨11,(by decide),(by decide),(by decide),alt,s5⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.2,t8⟩)
  have t10 : v 3 6 7 = true := by
    cases alt : v 3 6 7 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=4) (d:=11) (z:=12) (by decide) (by decide) t2 ⟨6,7,(by decide),(by decide),(by decide),(by decide),alt,t6,t9⟩)
  have t11 : v 0 4 6 = true := by
    cases alt : v 0 4 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=11) (f:=12) ⟨4,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t3,t6,t9⟩)
  have t12 : v 2 3 6 = false := by
    cases alt : v 2 3 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=7) (e:=8) ⟨3,6,(by decide),(by decide),(by decide),(by decide),alt,t10,L.central.1⟩)
  exact L.apart35 (a:=0) (b:=4) (d:=3) (z:=6) (by decide) (by decide) t11 ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,t12⟩

private theorem case204 : WordExcluded 3176 := by
  intro v L fits
  exact obstruction5 L (fits 0) (fits 1) (fits 2) (fits 8) (fits 9) (fits 11)

private theorem case774 : WordExcluded 11368 := by
  intro v L fits
  exact obstruction5 L (fits 0) (fits 1) (fits 2) (fits 8) (fits 9) (fits 11)

private theorem obstruction6 {v : Table} (L : Laws v)
    (s0 : v 2 3 4 = false) (s1 : v 3 4 5 = false) (s2 : v 4 5 6 = false) (s3 : v 8 9 10 = false) (s4 : v 9 10 11 = false) (s5 : v 12 13 14 = true) (s6 : v 13 14 15 = true) : False := by
  have t0 : v 5 6 11 = true := by
    cases alt : v 5 6 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=6) (f:=11) ⟨3,4,5,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t1 : v 5 6 14 = true := by
    cases alt : v 5 6 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=6) (f:=14) ⟨3,4,5,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t2 : v 2 7 8 = true := by
    cases alt : v 2 7 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨7,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.2,s3,s4⟩)
  have t3 : v 10 11 13 = true := by
    cases alt : v 10 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=13) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s3,s4,alt⟩)
  have t4 : v 5 8 9 = true := by
    cases alt : v 5 8 9 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=5) (b:=6) (d:=10) (z:=11) (by decide) (by decide) t0 ⟨8,9,(by decide),(by decide),(by decide),(by decide),alt,s3,s4⟩)
  have t5 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s3,s4⟩)
  have t6 : v 9 12 13 = false := by
    cases alt : v 9 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s5,s6⟩)
  have t7 : v 10 12 13 = false := by
    cases alt : v 10 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=10) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s5,s6⟩)
  have t8 : v 11 13 14 = false := by
    cases alt : v 11 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=10) (d:=14) (e:=15) ⟨11,13,(by decide),(by decide),(by decide),(by decide),t3,alt,s6⟩)
  have t9 : v 9 10 12 = true := by
    cases alt : v 9 10 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=6) (e:=12) (f:=13) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s3,alt,t7⟩)
  have t10 : v 4 5 8 = true := by
    cases alt : v 4 5 8 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=2) (b:=7) (d:=5) (z:=8) (by decide) (by decide) t2 ⟨3,4,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t11 : v 8 9 12 = false := by
    cases alt : v 8 9 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=4) (d:=9) (e:=12) ⟨5,8,(by decide),(by decide),(by decide),(by decide),t10,t4,alt⟩)
  have t12 : v 7 11 13 = false := by
    cases alt : v 7 11 13 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=12) (z:=13) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,t11,t6⟩)
  have t13 : v 5 7 11 = true := by
    cases alt : v 5 7 11 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=5) (b:=6) (d:=13) (z:=14) (by decide) (by decide) t1 ⟨7,11,(by decide),(by decide),(by decide),(by decide),alt,t12,t8⟩)
  have t14 : v 2 6 7 = true := by
    cases alt : v 2 6 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=13) (f:=14) ⟨6,7,11,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t5,t12,t8⟩)
  have t15 : v 4 5 7 = true := by
    cases alt : v 4 5 7 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=2) (b:=6) (d:=5) (z:=7) (by decide) (by decide) t14 ⟨3,4,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t16 : v 3 4 9 = true := by
    cases alt : v 3 4 9 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=2) (c:=7) (d:=4) (z:=9) ⟨6,(by decide),(by decide),(by decide),t14,L.central.2.1⟩ ⟨3,(by decide),(by decide),(by decide),s0,alt⟩)
  have t17 : v 4 9 10 = true := by
    cases alt : v 4 9 10 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=4) (c:=7) (d:=10) (z:=11) ⟨5,(by decide),(by decide),(by decide),t15,t13⟩ ⟨9,(by decide),(by decide),(by decide),alt,s4⟩)
  exact L.noPos (a:=3) (d:=10) (e:=12) ⟨4,9,(by decide),(by decide),(by decide),(by decide),t16,t17,t9⟩

private theorem case919 : WordExcluded 13410 := by
  intro v L fits
  exact obstruction6 L (fits 2) (fits 3) (fits 4) (fits 8) (fits 9) (fits 12) (fits 13)

private theorem case920 : WordExcluded 13411 := by
  intro v L fits
  exact obstruction6 L (fits 2) (fits 3) (fits 4) (fits 8) (fits 9) (fits 12) (fits 13)

private theorem obstruction7 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = false) (s1 : v 1 2 3 = false) (s2 : v 2 3 4 = false) (s3 : v 3 4 5 = true) (s4 : v 4 5 6 = true) (s5 : v 8 9 10 = false) (s6 : v 12 13 14 = true) (s7 : v 13 14 15 = true) : False := by
  have t0 : v 0 1 3 = false := by
    cases alt : v 0 1 3 with
    | false => rfl
    | true => exact False.elim (packet2p (L.packet (a:=0) (b:=1) (c:=2) (d:=3) (by decide) (by decide) (by decide)) s0 alt s1)
  have t1 : v 3 4 10 = true := by
    cases alt : v 3 4 10 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=4) (f:=10) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t2 : v 3 4 14 = true := by
    cases alt : v 3 4 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=4) (f:=14) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t3 : v 5 6 8 = false := by
    cases alt : v 5 6 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=6) (e:=8) ⟨4,5,(by decide),(by decide),(by decide),(by decide),s3,s4,alt⟩)
  have t4 : v 3 6 8 = true := by
    cases alt : v 3 6 8 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=4) (d:=9) (z:=10) (by decide) (by decide) t1 ⟨6,8,(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s5⟩)
  have t5 : v 0 5 6 = true := by
    cases alt : v 0 5 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t3,L.central.2.2.1,s5⟩)
  have t6 : v 9 10 13 = true := by
    cases alt : v 9 10 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=5) (e:=10) (f:=13) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t3,L.central.2.2.1,s5,alt⟩)
  have t7 : v 8 12 13 = false := by
    cases alt : v 8 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=8) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s6,s7⟩)
  have t8 : v 9 12 13 = false := by
    cases alt : v 9 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s6,s7⟩)
  have t9 : v 10 13 14 = false := by
    cases alt : v 10 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨10,13,(by decide),(by decide),(by decide),(by decide),t6,alt,s7⟩)
  have t10 : v 8 9 12 = true := by
    cases alt : v 8 9 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=5) (e:=12) (f:=13) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t3,L.central.2.2.1,alt,t8⟩)
  have t11 : v 2 3 6 = true := by
    cases alt : v 2 3 6 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=0) (b:=5) (d:=3) (z:=6) (by decide) (by decide) t5 ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t12 : v 2 3 8 = true := by
    cases alt : v 2 3 8 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=2) (b:=3) (c:=6) (d:=8) (by decide) (by decide) (by decide)) t11 alt t4)
  have t13 : v 6 8 12 = false := by
    cases alt : v 6 8 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=8) (e:=12) ⟨3,6,(by decide),(by decide),(by decide),(by decide),t11,t4,alt⟩)
  have t14 : v 3 8 9 = false := by
    cases alt : v 3 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=12) ⟨3,8,(by decide),(by decide),(by decide),(by decide),t12,alt,t10⟩)
  have t15 : v 5 10 13 = false := by
    cases alt : v 5 10 13 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=5) (b:=10) (d:=12) (z:=13) (by decide) (by decide) alt ⟨6,8,(by decide),(by decide),(by decide),(by decide),t3,t13,t7⟩)
  have t16 : v 4 5 10 = false := by
    cases alt : v 4 5 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=3) (c:=5) (d:=9) (z:=10) ⟨4,(by decide),(by decide),(by decide),s3,alt⟩ ⟨8,(by decide),(by decide),(by decide),t14,s5⟩)
  have t17 : v 1 3 8 = true := by
    cases alt : v 1 3 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=9) (f:=10) ⟨1,3,8,(by decide),(by decide),(by decide),(by decide),(by decide),t0,alt,t14,s5⟩)
  have t18 : v 3 5 10 = true := by
    cases alt : v 3 5 10 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=4) (d:=13) (z:=14) (by decide) (by decide) t2 ⟨5,10,(by decide),(by decide),(by decide),(by decide),alt,t15,t9⟩)
  have t19 : v 0 4 5 = true := by
    cases alt : v 0 4 5 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=13) (f:=14) ⟨4,5,10,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t16,t15,t9⟩)
  have t20 : v 1 6 8 = true := by
    cases alt : v 1 6 8 with
    | true => rfl
    | false => exact False.elim (packet0m (L.packet (a:=1) (b:=3) (c:=6) (d:=8) (by decide) (by decide) (by decide)) t17 alt t4)
  have t21 : v 2 3 5 = true := by
    cases alt : v 2 3 5 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=0) (b:=4) (d:=3) (z:=5) (by decide) (by decide) t19 ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t22 : v 1 2 6 = true := by
    cases alt : v 1 2 6 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=0) (c:=5) (d:=2) (z:=6) ⟨4,(by decide),(by decide),(by decide),t19,s4⟩ ⟨1,(by decide),(by decide),(by decide),s0,alt⟩)
  have t23 : v 1 2 8 = true := by
    cases alt : v 1 2 8 with
    | true => rfl
    | false => exact False.elim (packet3m (L.packet (a:=1) (b:=2) (c:=6) (d:=8) (by decide) (by decide) (by decide)) t22 alt t20)
  have t24 : v 2 8 9 = true := by
    cases alt : v 2 8 9 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=2) (c:=5) (d:=9) (z:=10) ⟨3,(by decide),(by decide),(by decide),t21,t18⟩ ⟨8,(by decide),(by decide),(by decide),alt,s5⟩)
  exact L.noPos (a:=1) (d:=9) (e:=12) ⟨2,8,(by decide),(by decide),(by decide),(by decide),t23,t24,t10⟩

private theorem case855 : WordExcluded 12888 := by
  intro v L fits
  exact obstruction7 L (fits 0) (fits 1) (fits 2) (fits 3) (fits 4) (fits 8) (fits 12) (fits 13)

private theorem case975 : WordExcluded 13912 := by
  intro v L fits
  exact obstruction7 L (fits 0) (fits 1) (fits 2) (fits 3) (fits 4) (fits 8) (fits 12) (fits 13)

private theorem obstruction8 {v : Table} (L : Laws v)
    (s0 : v 1 2 3 = false) (s1 : v 2 3 4 = false) (s2 : v 3 4 5 = false) (s3 : v 5 6 7 = false) (s4 : v 8 9 10 = false) (s5 : v 9 10 11 = false) (s6 : v 12 13 14 = true) (s7 : v 13 14 15 = true) : False := by
  have t0 : v 4 5 11 = true := by
    cases alt : v 4 5 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=5) (f:=11) ⟨2,3,4,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t1 : v 1 7 8 = true := by
    cases alt : v 1 7 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=10) (f:=11) ⟨7,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.2,s4,s5⟩)
  have t2 : v 10 11 13 = true := by
    cases alt : v 10 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=13) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s4,s5,alt⟩)
  have t3 : v 4 8 9 = true := by
    cases alt : v 4 8 9 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=4) (b:=5) (d:=10) (z:=11) (by decide) (by decide) t0 ⟨8,9,(by decide),(by decide),(by decide),(by decide),alt,s4,s5⟩)
  have t4 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s4,s5⟩)
  have t5 : v 9 12 13 = false := by
    cases alt : v 9 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s6,s7⟩)
  have t6 : v 11 13 14 = false := by
    cases alt : v 11 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=10) (d:=14) (e:=15) ⟨11,13,(by decide),(by decide),(by decide),(by decide),t2,alt,s7⟩)
  have t7 : v 3 4 8 = true := by
    cases alt : v 3 4 8 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=1) (b:=7) (d:=4) (z:=8) (by decide) (by decide) t1 ⟨2,3,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t8 : v 8 9 12 = false := by
    cases alt : v 8 9 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=9) (e:=12) ⟨4,8,(by decide),(by decide),(by decide),(by decide),t7,t3,alt⟩)
  have t9 : v 7 11 13 = true := by
    cases alt : v 7 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=5) (e:=13) (f:=14) ⟨6,7,11,(by decide),(by decide),(by decide),(by decide),(by decide),s3,t4,alt,t6⟩)
  exact L.apart35 (a:=7) (b:=11) (d:=12) (z:=13) (by decide) (by decide) t9 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,t8,t5⟩

private theorem case909 : WordExcluded 13393 := by
  intro v L fits
  exact obstruction8 L (fits 1) (fits 2) (fits 3) (fits 5) (fits 8) (fits 9) (fits 12) (fits 13)

private theorem obstruction9 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = false) (s1 : v 1 2 3 = false) (s2 : v 2 3 4 = false) (s3 : v 8 9 10 = false) (s4 : v 9 10 11 = false) (s5 : v 12 13 14 = true) (s6 : v 13 14 15 = true) : False := by
  have t0 : v 3 4 6 = true := by
    cases alt : v 3 4 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=4) (f:=6) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t1 : v 3 4 11 = true := by
    cases alt : v 3 4 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=4) (f:=11) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t2 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=7) (e:=8) ⟨4,6,(by decide),(by decide),(by decide),(by decide),t0,alt,L.central.1⟩)
  have t3 : v 0 7 8 = true := by
    cases alt : v 0 7 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=10) (f:=11) ⟨7,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.2,s3,s4⟩)
  have t4 : v 10 11 13 = true := by
    cases alt : v 10 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=13) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s3,s4,alt⟩)
  have t5 : v 3 8 9 = true := by
    cases alt : v 3 8 9 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=4) (d:=10) (z:=11) (by decide) (by decide) t1 ⟨8,9,(by decide),(by decide),(by decide),(by decide),alt,s3,s4⟩)
  have t6 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s3,s4⟩)
  have t7 : v 9 12 13 = false := by
    cases alt : v 9 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s5,s6⟩)
  have t8 : v 11 13 14 = false := by
    cases alt : v 11 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=10) (d:=14) (e:=15) ⟨11,13,(by decide),(by decide),(by decide),(by decide),t4,alt,s6⟩)
  have t9 : v 7 11 13 = true := by
    cases alt : v 7 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=13) (f:=14) ⟨6,7,11,(by decide),(by decide),(by decide),(by decide),(by decide),t2,t6,alt,t8⟩)
  have t10 : v 2 3 8 = true := by
    cases alt : v 2 3 8 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=0) (b:=7) (d:=3) (z:=8) (by decide) (by decide) t3 ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t11 : v 8 9 12 = false := by
    cases alt : v 8 9 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=12) ⟨3,8,(by decide),(by decide),(by decide),(by decide),t10,t5,alt⟩)
  exact L.apart35 (a:=7) (b:=11) (d:=12) (z:=13) (by decide) (by decide) t9 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,t11,t7⟩

private theorem case924 : WordExcluded 13416 := by
  intro v L fits
  exact obstruction9 L (fits 0) (fits 1) (fits 2) (fits 8) (fits 9) (fits 12) (fits 13)

private theorem obstruction10 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 1 2 3 = true) (s2 : v 4 5 6 = false) (s3 : v 5 6 7 = false) (s4 : v 8 9 10 = false) (s5 : v 9 10 11 = false) (s6 : v 11 12 13 = true) (s7 : v 13 14 15 = false) : False := by
  have t0 : v 2 3 5 = false := by
    cases alt : v 2 3 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=5) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t1 : v 2 3 8 = false := by
    cases alt : v 2 3 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t2 : v 6 9 10 = false := by
    cases alt : v 6 9 10 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=6) (b:=8) (c:=9) (d:=10) (by decide) (by decide) (by decide)) L.central.2.2.1 alt s4)
  have t3 : v 3 8 9 = true := by
    cases alt : v 3 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨3,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t1,alt,s4,s5⟩)
  have t4 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s4,s5⟩)
  have t5 : v 5 6 9 = true := by
    cases alt : v 5 6 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,6,9,(by decide),(by decide),(by decide),(by decide),(by decide),s2,alt,t2,s5⟩)
  have t6 : v 3 5 6 = true := by
    cases alt : v 3 5 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=7) (f:=11) ⟨3,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),t0,alt,s3,t4⟩)
  have t7 : v 7 11 12 = true := by
    cases alt : v 7 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=11) (f:=12) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,t4,alt⟩)
  have t8 : v 7 11 15 = true := by
    cases alt : v 7 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=11) (f:=15) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,t4,alt⟩)
  have t9 : v 6 9 13 = false := by
    cases alt : v 6 9 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=9) (e:=13) ⟨5,6,(by decide),(by decide),(by decide),(by decide),t6,t5,alt⟩)
  have t10 : v 8 9 13 = true := by
    cases alt : v 8 9 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=7) (c:=12) (d:=9) (z:=13) ⟨11,(by decide),(by decide),(by decide),t7,s6⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.2,alt⟩)
  have t11 : v 7 9 13 = false := by
    cases alt : v 7 9 13 with
    | false => rfl
    | true => exact False.elim (packet1m (L.packet (a:=6) (b:=7) (c:=9) (d:=13) (by decide) (by decide) (by decide)) L.central.2.1 t9 alt)
  have t12 : v 9 13 14 = false := by
    cases alt : v 9 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=13) (e:=14) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t3,t10,alt⟩)
  exact L.apart35 (a:=7) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t8 ⟨9,13,(by decide),(by decide),(by decide),(by decide),t11,t12,s7⟩

private theorem case186 : WordExcluded 3147 := by
  intro v L fits
  exact obstruction10 L (fits 0) (fits 1) (fits 4) (fits 5) (fits 8) (fits 9) (fits 11) (fits 13)

private theorem obstruction11 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 1 2 3 = true) (s2 : v 4 5 6 = false) (s3 : v 5 6 7 = false) (s4 : v 8 9 10 = false) (s5 : v 9 10 11 = false) (s6 : v 11 12 13 = false) (s7 : v 12 13 14 = false) (s8 : v 13 14 15 = false) : False := by
  have t0 : v 2 3 5 = false := by
    cases alt : v 2 3 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=5) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t1 : v 2 3 8 = false := by
    cases alt : v 2 3 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t2 : v 6 9 10 = false := by
    cases alt : v 6 9 10 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=6) (b:=8) (c:=9) (d:=10) (by decide) (by decide) (by decide)) L.central.2.2.1 alt s4)
  have t3 : v 3 8 9 = true := by
    cases alt : v 3 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨3,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t1,alt,s4,s5⟩)
  have t4 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s4,s5⟩)
  have t5 : v 5 6 9 = true := by
    cases alt : v 5 6 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,6,9,(by decide),(by decide),(by decide),(by decide),(by decide),s2,alt,t2,s5⟩)
  have t6 : v 4 11 12 = true := by
    cases alt : v 4 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s6,s7,s8⟩)
  have t7 : v 3 5 6 = true := by
    cases alt : v 3 5 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=7) (f:=11) ⟨3,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),t0,alt,s3,t4⟩)
  have t8 : v 7 11 15 = true := by
    cases alt : v 7 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=11) (f:=15) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,t4,alt⟩)
  have t9 : v 6 9 13 = false := by
    cases alt : v 6 9 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=9) (e:=13) ⟨5,6,(by decide),(by decide),(by decide),(by decide),t7,t5,alt⟩)
  have t10 : v 6 7 12 = true := by
    cases alt : v 6 7 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=4) (b:=11) (d:=7) (z:=12) (by decide) (by decide) t6 ⟨5,6,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t11 : v 7 12 13 = true := by
    cases alt : v 7 12 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t8 ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s7,s8⟩)
  have t12 : v 7 9 13 = false := by
    cases alt : v 7 9 13 with
    | false => rfl
    | true => exact False.elim (packet1m (L.packet (a:=6) (b:=7) (c:=9) (d:=13) (by decide) (by decide) (by decide)) L.central.2.1 t9 alt)
  have t13 : v 8 9 13 = true := by
    cases alt : v 8 9 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=6) (c:=12) (d:=9) (z:=13) ⟨7,(by decide),(by decide),(by decide),t10,t11⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.1,alt⟩)
  have t14 : v 9 13 14 = true := by
    cases alt : v 9 13 14 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t8 ⟨9,13,(by decide),(by decide),(by decide),(by decide),t12,alt,s8⟩)
  exact L.noPos (a:=3) (d:=13) (e:=14) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t3,t13,t14⟩

private theorem case6 : WordExcluded 1099 := by
  intro v L fits
  exact obstruction11 L (fits 0) (fits 1) (fits 4) (fits 5) (fits 8) (fits 9) (fits 11) (fits 12) (fits 13)

private theorem obstruction12 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 1 2 3 = true) (s2 : v 2 3 4 = false) (s3 : v 3 4 5 = false) (s4 : v 4 5 6 = false) (s5 : v 5 6 7 = true) (s6 : v 8 9 10 = true) (s7 : v 9 10 11 = true) (s8 : v 10 11 12 = false) (s9 : v 11 12 13 = false) (s10 : v 12 13 14 = false) : False := by
  have t0 : v 2 3 8 = false := by
    cases alt : v 2 3 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t1 : v 5 6 14 = true := by
    cases alt : v 5 6 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=6) (f:=14) ⟨3,4,5,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,s4,alt⟩)
  have t2 : v 3 4 6 = false := by
    cases alt : v 3 4 6 with
    | false => rfl
    | true => exact False.elim (packet2p (L.packet (a:=3) (b:=4) (c:=5) (d:=6) (by decide) (by decide) (by decide)) s3 alt s4)
  have t3 : v 3 8 9 = false := by
    cases alt : v 3 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=10) (e:=11) ⟨8,9,(by decide),(by decide),(by decide),(by decide),alt,s6,s7⟩)
  have t4 : v 1 10 11 = true := by
    cases alt : v 1 10 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=13) (f:=14) ⟨10,11,12,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s8,s9,s10⟩)
  have t5 : v 2 10 11 = true := by
    cases alt : v 2 10 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=13) (f:=14) ⟨10,11,12,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s8,s9,s10⟩)
  have t6 : v 7 10 11 = true := by
    cases alt : v 7 10 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=13) (f:=14) ⟨10,11,12,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s8,s9,s10⟩)
  have t7 : v 5 11 12 = true := by
    cases alt : v 5 11 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=5) (b:=6) (d:=13) (z:=14) (by decide) (by decide) t1 ⟨11,12,(by decide),(by decide),(by decide),(by decide),alt,s9,s10⟩)
  have t8 : v 2 6 7 = false := by
    cases alt : v 2 6 7 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=7) (d:=8) (z:=9) ⟨6,(by decide),(by decide),(by decide),alt,L.central.2.1⟩ ⟨3,(by decide),(by decide),(by decide),t0,t3⟩)
  have t9 : v 4 5 11 = true := by
    cases alt : v 4 5 11 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=2) (b:=10) (d:=5) (z:=11) (by decide) (by decide) t5 ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t10 : v 6 7 10 = false := by
    cases alt : v 6 7 10 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=10) (e:=11) ⟨6,7,(by decide),(by decide),(by decide),(by decide),s5,alt,t6⟩)
  have t11 : v 0 4 5 = false := by
    cases alt : v 0 4 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=11) (e:=12) ⟨4,5,(by decide),(by decide),(by decide),(by decide),alt,t9,t7⟩)
  have t12 : v 4 6 7 = true := by
    cases alt : v 4 6 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=7) (f:=10) ⟨3,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),s2,t2,alt,t10⟩)
  have t13 : v 1 2 6 = false := by
    cases alt : v 1 2 6 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=0) (c:=2) (d:=5) (z:=6) ⟨1,(by decide),(by decide),(by decide),s0,alt⟩ ⟨4,(by decide),(by decide),(by decide),t11,s4⟩)
  have t14 : v 6 7 11 = true := by
    cases alt : v 6 7 11 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=1) (b:=10) (d:=7) (z:=11) (by decide) (by decide) t4 ⟨2,6,(by decide),(by decide),(by decide),(by decide),t13,t8,alt⟩)
  have t15 : v 7 10 14 = true := by
    cases alt : v 7 10 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=10) (f:=14) ⟨2,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t13,t8,t10,alt⟩)
  have t16 : v 7 11 12 = false := by
    cases alt : v 7 11 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=4) (d:=11) (e:=12) ⟨6,7,(by decide),(by decide),(by decide),(by decide),t12,t14,alt⟩)
  exact L.apart35 (a:=7) (b:=10) (d:=13) (z:=14) (by decide) (by decide) t15 ⟨11,12,(by decide),(by decide),(by decide),(by decide),t16,s9,s10⟩

private theorem case560 : WordExcluded 9059 := by
  intro v L fits
  exact obstruction12 L (fits 0) (fits 1) (fits 2) (fits 3) (fits 4) (fits 5) (fits 8) (fits 9) (fits 10) (fits 11) (fits 12)

private theorem obstruction13 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 2 3 4 = true) (s2 : v 3 4 5 = true) (s3 : v 4 5 6 = false) (s4 : v 5 6 7 = false) (s5 : v 8 9 10 = false) (s6 : v 9 10 11 = false) (s7 : v 11 12 13 = true) (s8 : v 13 14 15 = false) : False := by
  have t0 : v 2 4 5 = true := by
    cases alt : v 2 4 5 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide)) s1 alt s2)
  have t1 : v 2 3 5 = true := by
    cases alt : v 2 3 5 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide)) s1 alt s2)
  have t2 : v 4 5 8 = false := by
    cases alt : v 4 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=5) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s1,s2,alt⟩)
  have t3 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s3 alt s4)
  have t4 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),s3,alt,L.central.2.2.1,s5⟩)
  have t5 : v 6 9 10 = false := by
    cases alt : v 6 9 10 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=6) (b:=8) (c:=9) (d:=10) (by decide) (by decide) (by decide)) L.central.2.2.1 alt s5)
  have t6 : v 5 8 9 = true := by
    cases alt : v 5 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t2,alt,s5,s6⟩)
  have t7 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s5,s6⟩)
  have t8 : v 4 6 8 = true := by
    cases alt : v 4 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s5,s6⟩)
  have t9 : v 1 2 4 = false := by
    cases alt : v 1 2 4 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=4) (e:=5) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t0⟩)
  have t10 : v 3 5 6 = false := by
    cases alt : v 3 5 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,5,(by decide),(by decide),(by decide),(by decide),t1,alt,t4⟩)
  have t11 : v 2 4 6 = true := by
    cases alt : v 2 4 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=7) (f:=11) ⟨2,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),t9,alt,t3,t7⟩)
  have t12 : v 7 11 12 = true := by
    cases alt : v 7 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=11) (f:=12) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t10,s4,t7,alt⟩)
  have t13 : v 7 11 15 = true := by
    cases alt : v 7 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=11) (f:=15) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t10,s4,t7,alt⟩)
  have t14 : v 3 4 6 = false := by
    cases alt : v 3 4 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s1,alt,t8⟩)
  have t15 : v 8 9 13 = true := by
    cases alt : v 8 9 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=7) (c:=12) (d:=9) (z:=13) ⟨11,(by decide),(by decide),(by decide),t12,s7⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.2,alt⟩)
  have t16 : v 4 6 9 = true := by
    cases alt : v 4 6 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨4,6,9,(by decide),(by decide),(by decide),(by decide),(by decide),t14,alt,t5,s6⟩)
  have t17 : v 6 7 13 = true := by
    cases alt : v 6 7 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=5) (c:=9) (d:=7) (z:=13) ⟨8,(by decide),(by decide),(by decide),t6,t15⟩ ⟨6,(by decide),(by decide),(by decide),s4,alt⟩)
  have t18 : v 9 13 14 = false := by
    cases alt : v 9 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=13) (e:=14) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t6,t15,alt⟩)
  have t19 : v 6 9 13 = false := by
    cases alt : v 6 9 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=13) ⟨4,6,(by decide),(by decide),(by decide),(by decide),t11,t16,alt⟩)
  have t20 : v 7 9 13 = false := by
    cases alt : v 7 9 13 with
    | false => rfl
    | true => exact False.elim (packet0m (L.packet (a:=6) (b:=7) (c:=9) (d:=13) (by decide) (by decide) (by decide)) t17 t19 alt)
  exact L.apart35 (a:=7) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t13 ⟨9,13,(by decide),(by decide),(by decide),(by decide),t20,t18,s8⟩

private theorem case188 : WordExcluded 3149 := by
  intro v L fits
  exact obstruction13 L (fits 0) (fits 2) (fits 3) (fits 4) (fits 5) (fits 8) (fits 9) (fits 11) (fits 13)

private theorem obstruction14 {v : Table} (L : Laws v)
    (s0 : v 1 2 3 = true) (s1 : v 2 3 4 = true) (s2 : v 3 4 5 = false) (s3 : v 4 5 6 = false) (s4 : v 5 6 7 = false) (s5 : v 8 9 10 = false) (s6 : v 10 11 12 = true) (s7 : v 11 12 13 = false) (s8 : v 12 13 14 = false) (s9 : v 13 14 15 = false) : False := by
  have t0 : v 3 4 8 = false := by
    cases alt : v 3 4 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=1) (d:=4) (e:=8) ⟨2,3,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t1 : v 6 7 10 = true := by
    cases alt : v 6 7 10 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=7) (f:=10) ⟨4,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,s4,alt⟩)
  have t2 : v 6 7 11 = true := by
    cases alt : v 6 7 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=7) (f:=11) ⟨4,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,s4,alt⟩)
  have t3 : v 6 7 15 = true := by
    cases alt : v 6 7 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=7) (f:=15) ⟨4,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,s4,alt⟩)
  have t4 : v 4 5 7 = false := by
    cases alt : v 4 5 7 with
    | false => rfl
    | true => exact False.elim (packet2p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s3 alt s4)
  have t5 : v 9 10 15 = true := by
    cases alt : v 9 10 15 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=15) (by decide) (by decide) t3 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s5,alt⟩)
  have t6 : v 7 10 11 = false := by
    cases alt : v 7 10 11 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=6) (d:=11) (e:=12) ⟨7,10,(by decide),(by decide),(by decide),(by decide),t1,alt,s6⟩)
  have t7 : v 2 11 12 = true := by
    cases alt : v 2 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t8 : v 3 11 12 = true := by
    cases alt : v 3 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t9 : v 7 11 12 = true := by
    cases alt : v 7 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t10 : v 6 12 13 = true := by
    cases alt : v 6 12 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=14) (z:=15) (by decide) (by decide) t3 ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s8,s9⟩)
  have t11 : v 9 12 13 = true := by
    cases alt : v 9 12 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=9) (b:=10) (d:=14) (z:=15) (by decide) (by decide) t5 ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s8,s9⟩)
  have t12 : v 8 9 12 = true := by
    cases alt : v 8 9 12 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=6) (c:=11) (d:=9) (z:=12) ⟨7,(by decide),(by decide),(by decide),t2,t9⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.1,alt⟩)
  have t13 : v 5 7 10 = true := by
    cases alt : v 5 7 10 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨4,5,7,(by decide),(by decide),(by decide),(by decide),(by decide),s2,t4,alt,t6⟩)
  have t14 : v 5 6 12 = true := by
    cases alt : v 5 6 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=11) (d:=6) (z:=12) (by decide) (by decide) t8 ⟨4,5,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t15 : v 1 5 6 = false := by
    cases alt : v 1 5 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=1) (d:=12) (e:=13) ⟨5,6,(by decide),(by decide),(by decide),(by decide),alt,t14,t10⟩)
  have t16 : v 4 8 9 = false := by
    cases alt : v 4 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=4) (d:=12) (e:=13) ⟨8,9,(by decide),(by decide),(by decide),(by decide),alt,t12,t11⟩)
  have t17 : v 2 3 7 = false := by
    cases alt : v 2 3 7 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=1) (c:=3) (d:=6) (z:=7) ⟨2,(by decide),(by decide),(by decide),s0,alt⟩ ⟨5,(by decide),(by decide),(by decide),t15,s4⟩)
  have t18 : v 3 7 10 = false := by
    cases alt : v 3 7 10 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=7) (d:=9) (z:=10) (by decide) (by decide) alt ⟨4,8,(by decide),(by decide),(by decide),(by decide),t0,t16,s5⟩)
  have t19 : v 7 10 12 = true := by
    cases alt : v 7 10 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=2) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t7 ⟨3,7,(by decide),(by decide),(by decide),(by decide),t17,t18,alt⟩)
  have t20 : v 10 11 15 = true := by
    cases alt : v 10 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=11) (f:=15) ⟨3,7,10,(by decide),(by decide),(by decide),(by decide),(by decide),t17,t18,t6,alt⟩)
  have t21 : v 10 12 13 = false := by
    cases alt : v 10 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=12) (e:=13) ⟨7,10,(by decide),(by decide),(by decide),(by decide),t13,t19,alt⟩)
  exact L.apart35 (a:=10) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t20 ⟨12,13,(by decide),(by decide),(by decide),(by decide),t21,s8,s9⟩

private theorem case62 : WordExcluded 1606 := by
  intro v L fits
  exact obstruction14 L (fits 1) (fits 2) (fits 3) (fits 4) (fits 5) (fits 8) (fits 10) (fits 11) (fits 12) (fits 13)

private theorem obstruction15 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = false) (s1 : v 1 2 3 = false) (s2 : v 2 3 4 = false) (s3 : v 3 4 5 = true) (s4 : v 4 5 6 = true) (s5 : v 8 9 10 = false) (s6 : v 11 12 13 = true) (s7 : v 12 13 14 = true) : False := by
  have t0 : v 0 1 3 = false := by
    cases alt : v 0 1 3 with
    | false => rfl
    | true => exact False.elim (packet2p (L.packet (a:=0) (b:=1) (c:=2) (d:=3) (by decide) (by decide) (by decide)) s0 alt s1)
  have t1 : v 3 4 10 = true := by
    cases alt : v 3 4 10 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=4) (f:=10) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t2 : v 3 4 13 = true := by
    cases alt : v 3 4 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=4) (f:=13) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,s2,alt⟩)
  have t3 : v 5 6 8 = false := by
    cases alt : v 5 6 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=6) (e:=8) ⟨4,5,(by decide),(by decide),(by decide),(by decide),s3,s4,alt⟩)
  have t4 : v 3 6 8 = true := by
    cases alt : v 3 6 8 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=4) (d:=9) (z:=10) (by decide) (by decide) t1 ⟨6,8,(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s5⟩)
  have t5 : v 0 5 6 = true := by
    cases alt : v 0 5 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t3,L.central.2.2.1,s5⟩)
  have t6 : v 9 10 12 = true := by
    cases alt : v 9 10 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=5) (e:=10) (f:=12) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t3,L.central.2.2.1,s5,alt⟩)
  have t7 : v 8 11 12 = false := by
    cases alt : v 8 11 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=8) (d:=13) (e:=14) ⟨11,12,(by decide),(by decide),(by decide),(by decide),alt,s6,s7⟩)
  have t8 : v 9 11 12 = false := by
    cases alt : v 9 11 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=13) (e:=14) ⟨11,12,(by decide),(by decide),(by decide),(by decide),alt,s6,s7⟩)
  have t9 : v 10 12 13 = false := by
    cases alt : v 10 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=13) (e:=14) ⟨10,12,(by decide),(by decide),(by decide),(by decide),t6,alt,s7⟩)
  have t10 : v 8 9 11 = true := by
    cases alt : v 8 9 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=5) (e:=11) (f:=12) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t3,L.central.2.2.1,alt,t8⟩)
  have t11 : v 2 3 6 = true := by
    cases alt : v 2 3 6 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=0) (b:=5) (d:=3) (z:=6) (by decide) (by decide) t5 ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t12 : v 2 3 8 = true := by
    cases alt : v 2 3 8 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=2) (b:=3) (c:=6) (d:=8) (by decide) (by decide) (by decide)) t11 alt t4)
  have t13 : v 6 8 11 = false := by
    cases alt : v 6 8 11 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=8) (e:=11) ⟨3,6,(by decide),(by decide),(by decide),(by decide),t11,t4,alt⟩)
  have t14 : v 3 8 9 = false := by
    cases alt : v 3 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=11) ⟨3,8,(by decide),(by decide),(by decide),(by decide),t12,alt,t10⟩)
  have t15 : v 5 10 12 = false := by
    cases alt : v 5 10 12 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=5) (b:=10) (d:=11) (z:=12) (by decide) (by decide) alt ⟨6,8,(by decide),(by decide),(by decide),(by decide),t3,t13,t7⟩)
  have t16 : v 4 5 10 = false := by
    cases alt : v 4 5 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=3) (c:=5) (d:=9) (z:=10) ⟨4,(by decide),(by decide),(by decide),s3,alt⟩ ⟨8,(by decide),(by decide),(by decide),t14,s5⟩)
  have t17 : v 1 3 8 = true := by
    cases alt : v 1 3 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=9) (f:=10) ⟨1,3,8,(by decide),(by decide),(by decide),(by decide),(by decide),t0,alt,t14,s5⟩)
  have t18 : v 3 5 10 = true := by
    cases alt : v 3 5 10 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=4) (d:=12) (z:=13) (by decide) (by decide) t2 ⟨5,10,(by decide),(by decide),(by decide),(by decide),alt,t15,t9⟩)
  have t19 : v 0 4 5 = true := by
    cases alt : v 0 4 5 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=12) (f:=13) ⟨4,5,10,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t16,t15,t9⟩)
  have t20 : v 1 6 8 = true := by
    cases alt : v 1 6 8 with
    | true => rfl
    | false => exact False.elim (packet0m (L.packet (a:=1) (b:=3) (c:=6) (d:=8) (by decide) (by decide) (by decide)) t17 alt t4)
  have t21 : v 2 3 5 = true := by
    cases alt : v 2 3 5 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=0) (b:=4) (d:=3) (z:=5) (by decide) (by decide) t19 ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t22 : v 1 2 6 = true := by
    cases alt : v 1 2 6 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=0) (c:=5) (d:=2) (z:=6) ⟨4,(by decide),(by decide),(by decide),t19,s4⟩ ⟨1,(by decide),(by decide),(by decide),s0,alt⟩)
  have t23 : v 1 2 8 = true := by
    cases alt : v 1 2 8 with
    | true => rfl
    | false => exact False.elim (packet3m (L.packet (a:=1) (b:=2) (c:=6) (d:=8) (by decide) (by decide) (by decide)) t22 alt t20)
  have t24 : v 2 8 9 = true := by
    cases alt : v 2 8 9 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=2) (c:=5) (d:=9) (z:=10) ⟨3,(by decide),(by decide),(by decide),t21,t18⟩ ⟨8,(by decide),(by decide),(by decide),alt,s5⟩)
  exact L.noPos (a:=1) (d:=9) (e:=11) ⟨2,8,(by decide),(by decide),(by decide),(by decide),t23,t24,t10⟩

private theorem case465 : WordExcluded 6744 := by
  intro v L fits
  exact obstruction15 L (fits 0) (fits 1) (fits 2) (fits 3) (fits 4) (fits 8) (fits 11) (fits 12)

private theorem obstruction16 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 1 2 3 = true) (s2 : v 3 4 5 = true) (s3 : v 4 5 6 = true) (s4 : v 8 9 10 = false) (s5 : v 9 10 11 = true) (s6 : v 10 11 12 = true) (s7 : v 11 12 13 = false) (s8 : v 12 13 14 = false) (s9 : v 13 14 15 = false) : False := by
  have t0 : v 2 3 6 = false := by
    cases alt : v 2 3 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=6) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t1 : v 2 3 8 = false := by
    cases alt : v 2 3 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t2 : v 5 6 8 = false := by
    cases alt : v 5 6 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=6) (e:=8) ⟨4,5,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t3 : v 3 6 8 = true := by
    cases alt : v 3 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=9) (f:=10) ⟨3,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),t0,alt,L.central.2.2.1,s4⟩)
  have t4 : v 2 5 6 = true := by
    cases alt : v 2 5 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t2,L.central.2.2.1,s4⟩)
  have t5 : v 9 10 15 = true := by
    cases alt : v 9 10 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=5) (e:=10) (f:=15) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t2,L.central.2.2.1,s4,alt⟩)
  have t6 : v 1 11 12 = true := by
    cases alt : v 1 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t7 : v 5 11 12 = true := by
    cases alt : v 5 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=5) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t8 : v 12 14 15 = false := by
    cases alt : v 12 14 15 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=12) (b:=13) (c:=14) (d:=15) (by decide) (by decide) (by decide)) s8 alt s9)
  have t9 : v 9 12 13 = true := by
    cases alt : v 9 12 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=9) (b:=10) (d:=14) (z:=15) (by decide) (by decide) t5 ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s8,s9⟩)
  have t10 : v 8 9 12 = true := by
    cases alt : v 8 9 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=5) (b:=11) (d:=9) (z:=12) (by decide) (by decide) t7 ⟨6,8,(by decide),(by decide),(by decide),(by decide),t2,L.central.2.2.1,alt⟩)
  have t11 : v 1 2 5 = false := by
    cases alt : v 1 2 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=5) (e:=6) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t4⟩)
  have t12 : v 8 12 13 = true := by
    cases alt : v 8 12 13 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=8) (b:=9) (c:=12) (d:=13) (by decide) (by decide) (by decide)) t10 alt t9)
  have t13 : v 3 8 9 = false := by
    cases alt : v 3 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=12) (e:=13) ⟨8,9,(by decide),(by decide),(by decide),(by decide),alt,t10,t9⟩)
  have t14 : v 6 8 12 = false := by
    cases alt : v 6 8 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=12) (e:=13) ⟨6,8,(by decide),(by decide),(by decide),(by decide),t3,alt,t12⟩)
  have t15 : v 2 5 10 = false := by
    cases alt : v 2 5 10 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=2) (b:=5) (d:=9) (z:=10) (by decide) (by decide) alt ⟨3,8,(by decide),(by decide),(by decide),(by decide),t1,t13,s4⟩)
  have t16 : v 5 10 11 = false := by
    cases alt : v 5 10 11 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=5) (c:=11) (d:=8) (z:=12) ⟨10,(by decide),(by decide),(by decide),alt,s6⟩ ⟨6,(by decide),(by decide),(by decide),t2,t14⟩)
  have t17 : v 8 12 14 = true := by
    cases alt : v 8 12 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=5) (e:=14) (f:=15) ⟨6,8,12,(by decide),(by decide),(by decide),(by decide),(by decide),t2,t14,alt,t8⟩)
  have t18 : v 5 10 12 = true := by
    cases alt : v 5 10 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=1) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t6 ⟨2,5,(by decide),(by decide),(by decide),(by decide),t11,t15,alt⟩)
  have t19 : v 10 11 15 = true := by
    cases alt : v 10 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=11) (f:=15) ⟨2,5,10,(by decide),(by decide),(by decide),(by decide),(by decide),t11,t15,t16,alt⟩)
  have t20 : v 8 9 14 = true := by
    cases alt : v 8 9 14 with
    | true => rfl
    | false => exact False.elim (packet3m (L.packet (a:=8) (b:=9) (c:=12) (d:=14) (by decide) (by decide) (by decide)) t10 alt t17)
  have t21 : v 9 13 14 = true := by
    cases alt : v 9 13 14 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=9) (c:=11) (d:=14) (z:=15) ⟨10,(by decide),(by decide),(by decide),s5,t19⟩ ⟨13,(by decide),(by decide),(by decide),alt,s9⟩)
  have t22 : v 10 12 13 = true := by
    cases alt : v 10 12 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=10) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t19 ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s8,s9⟩)
  have t23 : v 8 13 14 = true := by
    cases alt : v 8 13 14 with
    | true => rfl
    | false => exact False.elim (packet0m (L.packet (a:=8) (b:=9) (c:=13) (d:=14) (by decide) (by decide) (by decide)) t20 alt t21)
  have t24 : v 6 8 13 = true := by
    cases alt : v 6 8 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=5) (c:=12) (d:=8) (z:=13) ⟨10,(by decide),(by decide),(by decide),t18,t22⟩ ⟨6,(by decide),(by decide),(by decide),t2,alt⟩)
  exact L.noPos (a:=3) (d:=13) (e:=14) ⟨6,8,(by decide),(by decide),(by decide),(by decide),t3,t24,t23⟩

private theorem case78 : WordExcluded 1627 := by
  intro v L fits
  exact obstruction16 L (fits 0) (fits 1) (fits 3) (fits 4) (fits 8) (fits 9) (fits 10) (fits 11) (fits 12) (fits 13)

private theorem obstruction17 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 2 3 4 = true) (s2 : v 3 4 5 = true) (s3 : v 4 5 6 = false) (s4 : v 5 6 7 = false) (s5 : v 8 9 10 = false) (s6 : v 9 10 11 = false) (s7 : v 11 12 13 = false) (s8 : v 12 13 14 = false) (s9 : v 13 14 15 = false) : False := by
  have t0 : v 2 4 5 = true := by
    cases alt : v 2 4 5 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide)) s1 alt s2)
  have t1 : v 2 3 5 = true := by
    cases alt : v 2 3 5 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide)) s1 alt s2)
  have t2 : v 4 5 8 = false := by
    cases alt : v 4 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=5) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s1,s2,alt⟩)
  have t3 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s3 alt s4)
  have t4 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),s3,alt,L.central.2.2.1,s5⟩)
  have t5 : v 6 9 10 = false := by
    cases alt : v 6 9 10 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=6) (b:=8) (c:=9) (d:=10) (by decide) (by decide) (by decide)) L.central.2.2.1 alt s5)
  have t6 : v 5 8 9 = true := by
    cases alt : v 5 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t2,alt,s5,s6⟩)
  have t7 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s5,s6⟩)
  have t8 : v 4 6 8 = true := by
    cases alt : v 4 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s5,s6⟩)
  have t9 : v 11 13 14 = false := by
    cases alt : v 11 13 14 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=11) (b:=12) (c:=13) (d:=14) (by decide) (by decide) (by decide)) s7 alt s8)
  have t10 : v 3 11 12 = true := by
    cases alt : v 3 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t11 : v 1 2 4 = false := by
    cases alt : v 1 2 4 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=4) (e:=5) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t0⟩)
  have t12 : v 3 5 6 = false := by
    cases alt : v 3 5 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,5,(by decide),(by decide),(by decide),(by decide),t1,alt,t4⟩)
  have t13 : v 2 4 6 = true := by
    cases alt : v 2 4 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=7) (f:=11) ⟨2,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),t11,alt,t3,t7⟩)
  have t14 : v 3 4 11 = false := by
    cases alt : v 3 4 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=4) (d:=7) (z:=11) (by decide) (by decide) alt ⟨5,6,(by decide),(by decide),(by decide),(by decide),t12,s4,t7⟩)
  have t15 : v 7 11 15 = true := by
    cases alt : v 7 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=11) (f:=15) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t12,s4,t7,alt⟩)
  have t16 : v 3 4 6 = false := by
    cases alt : v 3 4 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s1,alt,t8⟩)
  have t17 : v 4 11 13 = true := by
    cases alt : v 4 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=14) (f:=15) ⟨4,11,13,(by decide),(by decide),(by decide),(by decide),(by decide),t14,alt,t9,s9⟩)
  have t18 : v 6 7 12 = true := by
    cases alt : v 6 7 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=11) (d:=7) (z:=12) (by decide) (by decide) t10 ⟨4,6,(by decide),(by decide),(by decide),(by decide),t16,t3,alt⟩)
  have t19 : v 7 12 13 = true := by
    cases alt : v 7 12 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t15 ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s8,s9⟩)
  have t20 : v 4 6 9 = true := by
    cases alt : v 4 6 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨4,6,9,(by decide),(by decide),(by decide),(by decide),(by decide),t16,alt,t5,s6⟩)
  have t21 : v 6 7 13 = true := by
    cases alt : v 6 7 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=4) (b:=11) (d:=7) (z:=13) (by decide) (by decide) t17 ⟨5,6,(by decide),(by decide),(by decide),(by decide),s3,s4,alt⟩)
  have t22 : v 8 9 13 = true := by
    cases alt : v 8 9 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=6) (c:=12) (d:=9) (z:=13) ⟨7,(by decide),(by decide),(by decide),t18,t19⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.1,alt⟩)
  have t23 : v 6 9 13 = false := by
    cases alt : v 6 9 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=13) ⟨4,6,(by decide),(by decide),(by decide),(by decide),t13,t20,alt⟩)
  have t24 : v 7 9 13 = false := by
    cases alt : v 7 9 13 with
    | false => rfl
    | true => exact False.elim (packet0m (L.packet (a:=6) (b:=7) (c:=9) (d:=13) (by decide) (by decide) (by decide)) t21 t23 alt)
  have t25 : v 9 13 14 = false := by
    cases alt : v 9 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=13) (e:=14) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t6,t22,alt⟩)
  exact L.apart35 (a:=7) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t15 ⟨9,13,(by decide),(by decide),(by decide),(by decide),t24,t25,s9⟩

private theorem case8 : WordExcluded 1101 := by
  intro v L fits
  exact obstruction17 L (fits 0) (fits 2) (fits 3) (fits 4) (fits 5) (fits 8) (fits 9) (fits 11) (fits 12) (fits 13)

private theorem obstruction18 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 1 2 3 = true) (s2 : v 2 3 4 = false) (s3 : v 3 4 5 = false) (s4 : v 4 5 6 = false) (s5 : v 5 6 7 = true) (s6 : v 8 9 10 = true) (s7 : v 11 12 13 = false) (s8 : v 12 13 14 = false) (s9 : v 13 14 15 = false) : False := by
  have t0 : v 2 3 8 = false := by
    cases alt : v 2 3 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t1 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=6) (f:=8) ⟨3,4,5,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,s4,alt⟩)
  have t2 : v 5 6 11 = true := by
    cases alt : v 5 6 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=6) (f:=11) ⟨3,4,5,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,s4,alt⟩)
  have t3 : v 5 6 15 = true := by
    cases alt : v 5 6 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=6) (f:=15) ⟨3,4,5,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,s4,alt⟩)
  have t4 : v 3 4 6 = false := by
    cases alt : v 3 4 6 with
    | false => rfl
    | true => exact False.elim (packet2p (L.packet (a:=3) (b:=4) (c:=5) (d:=6) (by decide) (by decide) (by decide)) s3 alt s4)
  have t5 : v 7 8 12 = false := by
    cases alt : v 7 8 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=8) (e:=12) ⟨6,7,(by decide),(by decide),(by decide),(by decide),s5,L.central.1,alt⟩)
  have t6 : v 7 9 12 = false := by
    cases alt : v 7 9 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=9) (e:=12) ⟨6,7,(by decide),(by decide),(by decide),(by decide),s5,L.central.2.1,alt⟩)
  have t7 : v 1 11 12 = true := by
    cases alt : v 1 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t8 : v 2 11 12 = true := by
    cases alt : v 2 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t9 : v 6 11 12 = true := by
    cases alt : v 6 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=6) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t10 : v 7 11 12 = true := by
    cases alt : v 7 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t11 : v 5 12 13 = true := by
    cases alt : v 5 12 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=5) (b:=6) (d:=14) (z:=15) (by decide) (by decide) t3 ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s8,s9⟩)
  have t12 : v 8 12 13 = true := by
    cases alt : v 8 12 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=14) (f:=15) ⟨8,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),t5,alt,s8,s9⟩)
  have t13 : v 9 12 13 = true := by
    cases alt : v 9 12 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=14) (f:=15) ⟨9,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),t6,alt,s8,s9⟩)
  have t14 : v 6 8 12 = false := by
    cases alt : v 6 8 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=12) (e:=13) ⟨6,8,(by decide),(by decide),(by decide),(by decide),t1,alt,t12⟩)
  have t15 : v 4 5 12 = true := by
    cases alt : v 4 5 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=2) (b:=11) (d:=5) (z:=12) (by decide) (by decide) t8 ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t16 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=11) (e:=12) ⟨6,7,(by decide),(by decide),(by decide),(by decide),s5,alt,t10⟩)
  have t17 : v 0 4 5 = false := by
    cases alt : v 0 4 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=12) (e:=13) ⟨4,5,(by decide),(by decide),(by decide),(by decide),alt,t15,t11⟩)
  have t18 : v 4 6 7 = true := by
    cases alt : v 4 6 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=7) (f:=11) ⟨3,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),s2,t4,alt,t16⟩)
  have t19 : v 1 2 6 = false := by
    cases alt : v 1 2 6 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=0) (c:=2) (d:=5) (z:=6) ⟨1,(by decide),(by decide),(by decide),s0,alt⟩ ⟨4,(by decide),(by decide),(by decide),t17,s4⟩)
  have t20 : v 2 6 8 = true := by
    cases alt : v 2 6 8 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=1) (b:=11) (d:=8) (z:=12) (by decide) (by decide) t7 ⟨2,6,(by decide),(by decide),(by decide),(by decide),t19,alt,t14⟩)
  have t21 : v 4 5 8 = true := by
    cases alt : v 4 5 8 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=2) (b:=6) (d:=5) (z:=8) (by decide) (by decide) t20 ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t22 : v 5 8 9 = false := by
    cases alt : v 5 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=4) (d:=9) (e:=10) ⟨5,8,(by decide),(by decide),(by decide),(by decide),t21,alt,s6⟩)
  have t23 : v 8 9 12 = true := by
    cases alt : v 8 9 12 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=5) (c:=11) (d:=9) (z:=12) ⟨6,(by decide),(by decide),(by decide),t2,t9⟩ ⟨8,(by decide),(by decide),(by decide),t22,alt⟩)
  have t24 : v 3 8 9 = false := by
    cases alt : v 3 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=12) (e:=13) ⟨8,9,(by decide),(by decide),(by decide),(by decide),alt,t23,t13⟩)
  have t25 : v 2 6 7 = false := by
    cases alt : v 2 6 7 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=7) (d:=8) (z:=9) ⟨6,(by decide),(by decide),(by decide),alt,L.central.2.1⟩ ⟨3,(by decide),(by decide),(by decide),t0,t24⟩)
  have t26 : v 6 7 12 = true := by
    cases alt : v 6 7 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=1) (b:=11) (d:=7) (z:=12) (by decide) (by decide) t7 ⟨2,6,(by decide),(by decide),(by decide),(by decide),t19,t25,alt⟩)
  have t27 : v 7 11 15 = true := by
    cases alt : v 7 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=11) (f:=15) ⟨2,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t19,t25,t16,alt⟩)
  have t28 : v 7 12 13 = false := by
    cases alt : v 7 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=4) (d:=12) (e:=13) ⟨6,7,(by decide),(by decide),(by decide),(by decide),t18,t26,alt⟩)
  exact L.apart35 (a:=7) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t27 ⟨12,13,(by decide),(by decide),(by decide),(by decide),t28,s8,s9⟩

private theorem case50 : WordExcluded 1379 := by
  intro v L fits
  exact obstruction18 L (fits 0) (fits 1) (fits 2) (fits 3) (fits 4) (fits 5) (fits 8) (fits 11) (fits 12) (fits 13)

private theorem obstruction19 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = false) (s1 : v 1 2 3 = false) (s2 : v 2 3 4 = true) (s3 : v 3 4 5 = true) (s4 : v 4 5 6 = false) (s5 : v 5 6 7 = false) (s6 : v 8 9 10 = false) (s7 : v 9 10 11 = false) (s8 : v 10 11 12 = true) (s9 : v 11 12 13 = true) (s10 : v 12 13 14 = false) (s11 : v 13 14 15 = false) : False := by
  have t0 : v 2 3 5 = true := by
    cases alt : v 2 3 5 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide)) s2 alt s3)
  have t1 : v 4 5 8 = false := by
    cases alt : v 4 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=5) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t2 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s4 alt s5)
  have t3 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),s4,alt,L.central.2.2.1,s6⟩)
  have t4 : v 7 10 11 = false := by
    cases alt : v 7 10 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=7) (b:=10) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s6,s7⟩)
  have t5 : v 5 8 9 = true := by
    cases alt : v 5 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t1,alt,s6,s7⟩)
  have t6 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s6,s7⟩)
  have t7 : v 4 6 8 = true := by
    cases alt : v 4 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s6,s7⟩)
  have t8 : v 10 12 13 = true := by
    cases alt : v 10 12 13 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=10) (b:=11) (c:=12) (d:=13) (by decide) (by decide) (by decide)) s8 alt s9)
  have t9 : v 12 14 15 = false := by
    cases alt : v 12 14 15 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=12) (b:=13) (c:=14) (d:=15) (by decide) (by decide) (by decide)) s10 alt s11)
  have t10 : v 3 5 6 = false := by
    cases alt : v 3 5 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,5,(by decide),(by decide),(by decide),(by decide),t0,alt,t3⟩)
  have t11 : v 6 7 10 = true := by
    cases alt : v 6 7 10 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t10,s5,alt,t4⟩)
  have t12 : v 3 7 11 = false := by
    cases alt : v 3 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=7) (d:=7) (z:=11) (by decide) (by decide) alt ⟨5,6,(by decide),(by decide),(by decide),(by decide),t10,s5,t6⟩)
  have t13 : v 7 11 12 = true := by
    cases alt : v 7 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=11) (f:=12) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t10,s5,t6,alt⟩)
  have t14 : v 7 11 15 = true := by
    cases alt : v 7 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=11) (f:=15) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t10,s5,t6,alt⟩)
  have t15 : v 3 4 6 = false := by
    cases alt : v 3 4 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,alt,t7⟩)
  have t16 : v 7 10 12 = false := by
    cases alt : v 7 10 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=6) (d:=12) (e:=13) ⟨7,10,(by decide),(by decide),(by decide),(by decide),t11,alt,t8⟩)
  have t17 : v 10 12 14 = true := by
    cases alt : v 10 12 14 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t14 ⟨10,12,(by decide),(by decide),(by decide),(by decide),t16,alt,t9⟩)
  have t18 : v 2 3 7 = true := by
    cases alt : v 2 3 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=7) (f:=11) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,alt,t12⟩)
  have t19 : v 9 10 12 = true := by
    cases alt : v 9 10 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t13 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s6,alt⟩)
  have t20 : v 8 9 13 = true := by
    cases alt : v 8 9 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=7) (c:=12) (d:=9) (z:=13) ⟨11,(by decide),(by decide),(by decide),t13,s9⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.2,alt⟩)
  have t21 : v 0 3 4 = true := by
    cases alt : v 0 3 4 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=7) (f:=11) ⟨3,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t15,t2,t6⟩)
  have t22 : v 5 9 10 = false := by
    cases alt : v 5 9 10 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=12) (e:=14) ⟨9,10,(by decide),(by decide),(by decide),(by decide),alt,t19,t17⟩)
  have t23 : v 5 9 13 = true := by
    cases alt : v 5 9 13 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=5) (b:=8) (c:=9) (d:=13) (by decide) (by decide) (by decide)) t5 alt t20)
  have t24 : v 9 13 14 = false := by
    cases alt : v 9 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=13) (e:=14) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t5,t20,alt⟩)
  have t25 : v 1 2 5 = true := by
    cases alt : v 1 2 5 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=0) (c:=4) (d:=2) (z:=5) ⟨3,(by decide),(by decide),(by decide),t21,s3⟩ ⟨1,(by decide),(by decide),(by decide),s0,alt⟩)
  have t26 : v 2 5 9 = false := by
    cases alt : v 2 5 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=1) (d:=9) (e:=13) ⟨2,5,(by decide),(by decide),(by decide),(by decide),t25,alt,t23⟩)
  have t27 : v 10 12 15 = false := by
    cases alt : v 10 12 15 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=9) (c:=12) (d:=14) (z:=15) ⟨10,(by decide),(by decide),(by decide),t19,alt⟩ ⟨13,(by decide),(by decide),(by decide),t24,s11⟩)
  have t28 : v 3 7 10 = false := by
    cases alt : v 3 7 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=7) (d:=9) (z:=10) ⟨3,(by decide),(by decide),(by decide),t18,alt⟩ ⟨5,(by decide),(by decide),(by decide),t26,t22⟩)
  have t29 : v 2 3 11 = false := by
    cases alt : v 2 3 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=2) (b:=3) (d:=10) (z:=11) (by decide) (by decide) alt ⟨5,9,(by decide),(by decide),(by decide),(by decide),t26,t22,s7⟩)
  have t30 : v 3 11 15 = false := by
    cases alt : v 3 11 15 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=11) (d:=12) (z:=15) (by decide) (by decide) alt ⟨7,10,(by decide),(by decide),(by decide),(by decide),t28,t16,t27⟩)
  exact L.noNeg (a:=0) (e:=11) (f:=15) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,t29,t30⟩

private theorem case187 : WordExcluded 3148 := by
  intro v L fits
  exact obstruction19 L (fits 0) (fits 1) (fits 2) (fits 3) (fits 4) (fits 5) (fits 8) (fits 9) (fits 10) (fits 11) (fits 12) (fits 13)

private theorem obstruction20 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = false) (s1 : v 1 2 3 = false) (s2 : v 4 5 6 = true) (s3 : v 5 6 7 = false) (s4 : v 8 9 10 = false) (s5 : v 9 10 11 = false) (s6 : v 12 13 14 = true) (s7 : v 13 14 15 = true) : False := by
  have t0 : v 7 10 11 = false := by
    cases alt : v 7 10 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=7) (b:=10) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s4,s5⟩)
  have t1 : v 0 7 8 = true := by
    cases alt : v 0 7 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=10) (f:=11) ⟨7,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.2,s4,s5⟩)
  have t2 : v 10 11 13 = true := by
    cases alt : v 10 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=13) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s4,s5,alt⟩)
  have t3 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s4,s5⟩)
  have t4 : v 4 6 8 = true := by
    cases alt : v 4 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s4,s5⟩)
  have t5 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=5) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s4,s5⟩)
  have t6 : v 8 12 13 = false := by
    cases alt : v 8 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=8) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s6,s7⟩)
  have t7 : v 9 12 13 = false := by
    cases alt : v 9 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s6,s7⟩)
  have t8 : v 11 13 14 = false := by
    cases alt : v 11 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=10) (d:=14) (e:=15) ⟨11,13,(by decide),(by decide),(by decide),(by decide),t2,alt,s7⟩)
  have t9 : v 2 3 8 = true := by
    cases alt : v 2 3 8 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=0) (b:=7) (d:=3) (z:=8) (by decide) (by decide) t1 ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t10 : v 7 11 13 = true := by
    cases alt : v 7 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=5) (e:=13) (f:=14) ⟨6,7,11,(by decide),(by decide),(by decide),(by decide),(by decide),s3,t3,alt,t8⟩)
  have t11 : v 4 5 8 = true := by
    cases alt : v 4 5 8 with
    | true => rfl
    | false => exact False.elim (packet3m (L.packet (a:=4) (b:=5) (c:=6) (d:=8) (by decide) (by decide) (by decide)) s2 alt t4)
  have t12 : v 6 8 12 = false := by
    cases alt : v 6 8 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=4) (d:=8) (e:=12) ⟨5,6,(by decide),(by decide),(by decide),(by decide),s2,t5,alt⟩)
  have t13 : v 8 9 12 = true := by
    cases alt : v 8 9 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=12) (z:=13) (by decide) (by decide) t10 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,alt,t7⟩)
  have t14 : v 3 8 9 = false := by
    cases alt : v 3 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=12) ⟨3,8,(by decide),(by decide),(by decide),(by decide),t9,alt,t13⟩)
  have t15 : v 9 10 13 = true := by
    cases alt : v 9 10 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=10) (z:=13) (by decide) (by decide) t10 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s4,alt⟩)
  have t16 : v 5 8 9 = false := by
    cases alt : v 5 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=4) (d:=9) (e:=12) ⟨5,8,(by decide),(by decide),(by decide),(by decide),t11,alt,t13⟩)
  have t17 : v 3 5 11 = false := by
    cases alt : v 3 5 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=5) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),t14,s4,s5⟩)
  have t18 : v 3 7 11 = false := by
    cases alt : v 3 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),t14,s4,s5⟩)
  have t19 : v 10 13 14 = false := by
    cases alt : v 10 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨10,13,(by decide),(by decide),(by decide),(by decide),t15,alt,s7⟩)
  have t20 : v 3 5 8 = true := by
    cases alt : v 3 5 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨5,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t16,s4,s5⟩)
  have t21 : v 2 3 5 = true := by
    cases alt : v 2 3 5 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=5) (f:=11) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,alt,t17⟩)
  have t22 : v 2 3 7 = true := by
    cases alt : v 2 3 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=7) (f:=11) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,alt,t18⟩)
  have t23 : v 3 5 6 = false := by
    cases alt : v 3 5 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,5,(by decide),(by decide),(by decide),(by decide),t21,alt,t5⟩)
  have t24 : v 0 3 5 = true := by
    cases alt : v 0 3 5 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=7) (f:=11) ⟨3,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t23,s3,t3⟩)
  have t25 : v 6 7 10 = true := by
    cases alt : v 6 7 10 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t23,s3,alt,t0⟩)
  have t26 : v 1 2 8 = true := by
    cases alt : v 1 2 8 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=0) (c:=5) (d:=2) (z:=8) ⟨3,(by decide),(by decide),(by decide),t24,t20⟩ ⟨1,(by decide),(by decide),(by decide),s0,alt⟩)
  have t27 : v 7 10 13 = false := by
    cases alt : v 7 10 13 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=6) (c:=10) (d:=12) (z:=13) ⟨7,(by decide),(by decide),(by decide),t25,alt⟩ ⟨8,(by decide),(by decide),(by decide),t12,t6⟩)
  have t28 : v 2 8 9 = false := by
    cases alt : v 2 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=1) (d:=9) (e:=12) ⟨2,8,(by decide),(by decide),(by decide),(by decide),t26,alt,t13⟩)
  have t29 : v 3 7 10 = false := by
    cases alt : v 3 7 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=7) (d:=9) (z:=10) ⟨3,(by decide),(by decide),(by decide),t22,alt⟩ ⟨8,(by decide),(by decide),(by decide),t28,s4⟩)
  have t30 : v 2 3 11 = false := by
    cases alt : v 2 3 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=2) (b:=3) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),t28,s4,s5⟩)
  have t31 : v 3 11 14 = false := by
    cases alt : v 3 11 14 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=11) (d:=13) (z:=14) (by decide) (by decide) alt ⟨7,10,(by decide),(by decide),(by decide),(by decide),t29,t27,t19⟩)
  exact L.noNeg (a:=0) (e:=11) (f:=14) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,t30,t31⟩

private theorem case912 : WordExcluded 13396 := by
  intro v L fits
  exact obstruction20 L (fits 0) (fits 1) (fits 4) (fits 5) (fits 8) (fits 9) (fits 12) (fits 13)

private theorem obstruction21 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = false) (s1 : v 1 2 3 = false) (s2 : v 2 3 4 = true) (s3 : v 3 4 5 = true) (s4 : v 4 5 6 = false) (s5 : v 5 6 7 = false) (s6 : v 8 9 10 = false) (s7 : v 9 10 11 = false) (s8 : v 12 13 14 = true) (s9 : v 13 14 15 = true) : False := by
  have t0 : v 2 3 5 = true := by
    cases alt : v 2 3 5 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide)) s2 alt s3)
  have t1 : v 4 5 8 = false := by
    cases alt : v 4 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=5) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t2 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s4 alt s5)
  have t3 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),s4,alt,L.central.2.2.1,s6⟩)
  have t4 : v 7 10 11 = false := by
    cases alt : v 7 10 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=7) (b:=10) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s6,s7⟩)
  have t5 : v 10 11 13 = true := by
    cases alt : v 10 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=13) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s6,s7,alt⟩)
  have t6 : v 5 8 9 = true := by
    cases alt : v 5 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t1,alt,s6,s7⟩)
  have t7 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s6,s7⟩)
  have t8 : v 2 6 8 = true := by
    cases alt : v 2 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s6,s7⟩)
  have t9 : v 3 6 8 = true := by
    cases alt : v 3 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s6,s7⟩)
  have t10 : v 8 12 13 = false := by
    cases alt : v 8 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=8) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s8,s9⟩)
  have t11 : v 9 12 13 = false := by
    cases alt : v 9 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s8,s9⟩)
  have t12 : v 11 13 14 = false := by
    cases alt : v 11 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=10) (d:=14) (e:=15) ⟨11,13,(by decide),(by decide),(by decide),(by decide),t5,alt,s9⟩)
  have t13 : v 3 5 6 = false := by
    cases alt : v 3 5 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,5,(by decide),(by decide),(by decide),(by decide),t0,alt,t3⟩)
  have t14 : v 7 11 13 = true := by
    cases alt : v 7 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=13) (f:=14) ⟨6,7,11,(by decide),(by decide),(by decide),(by decide),(by decide),t2,t7,alt,t12⟩)
  have t15 : v 6 7 10 = true := by
    cases alt : v 6 7 10 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t13,s5,alt,t4⟩)
  have t16 : v 3 6 11 = false := by
    cases alt : v 3 6 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=6) (d:=7) (z:=11) (by decide) (by decide) alt ⟨5,6,(by decide),(by decide),(by decide),(by decide),t13,s5,t7⟩)
  have t17 : v 3 7 11 = false := by
    cases alt : v 3 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=7) (d:=7) (z:=11) (by decide) (by decide) alt ⟨5,6,(by decide),(by decide),(by decide),(by decide),t13,s5,t7⟩)
  have t18 : v 8 9 12 = true := by
    cases alt : v 8 9 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=12) (z:=13) (by decide) (by decide) t14 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,alt,t11⟩)
  have t19 : v 9 10 13 = true := by
    cases alt : v 9 10 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=10) (z:=13) (by decide) (by decide) t14 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s6,alt⟩)
  have t20 : v 2 3 6 = true := by
    cases alt : v 2 3 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=6) (f:=11) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,alt,t16⟩)
  have t21 : v 2 3 7 = true := by
    cases alt : v 2 3 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=7) (f:=11) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,alt,t17⟩)
  have t22 : v 2 5 8 = false := by
    cases alt : v 2 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=12) ⟨5,8,(by decide),(by decide),(by decide),(by decide),alt,t6,t18⟩)
  have t23 : v 10 13 14 = false := by
    cases alt : v 10 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨10,13,(by decide),(by decide),(by decide),(by decide),t19,alt,s9⟩)
  have t24 : v 6 8 12 = false := by
    cases alt : v 6 8 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=8) (e:=12) ⟨3,6,(by decide),(by decide),(by decide),(by decide),t20,t9,alt⟩)
  have t25 : v 2 5 6 = false := by
    cases alt : v 2 5 6 with
    | false => rfl
    | true => exact False.elim (packet2m (L.packet (a:=2) (b:=5) (c:=6) (d:=8) (by decide) (by decide) (by decide)) alt t22 t3)
  have t26 : v 7 10 13 = false := by
    cases alt : v 7 10 13 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=6) (c:=10) (d:=12) (z:=13) ⟨7,(by decide),(by decide),(by decide),t15,alt⟩ ⟨8,(by decide),(by decide),(by decide),t24,t10⟩)
  have t27 : v 2 6 7 = false := by
    cases alt : v 2 6 7 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=2) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) t25 alt s5)
  have t28 : v 2 3 11 = false := by
    cases alt : v 2 3 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=2) (b:=3) (d:=7) (z:=11) (by decide) (by decide) alt ⟨5,6,(by decide),(by decide),(by decide),(by decide),t25,s5,t7⟩)
  have t29 : v 1 2 6 = true := by
    cases alt : v 1 2 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=7) (f:=11) ⟨1,2,6,(by decide),(by decide),(by decide),(by decide),(by decide),s0,alt,t27,t7⟩)
  have t30 : v 3 11 14 = true := by
    cases alt : v 3 11 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=11) (f:=14) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,t28,alt⟩)
  have t31 : v 1 2 8 = true := by
    cases alt : v 1 2 8 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=1) (b:=2) (c:=6) (d:=8) (by decide) (by decide) (by decide)) t29 alt t8)
  have t32 : v 3 7 10 = true := by
    cases alt : v 3 7 10 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=11) (d:=13) (z:=14) (by decide) (by decide) t30 ⟨7,10,(by decide),(by decide),(by decide),(by decide),alt,t26,t23⟩)
  have t33 : v 2 8 9 = false := by
    cases alt : v 2 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=1) (d:=9) (e:=12) ⟨2,8,(by decide),(by decide),(by decide),(by decide),t31,alt,t18⟩)
  exact L.apart44 (a:=2) (c:=7) (d:=9) (z:=10) ⟨3,(by decide),(by decide),(by decide),t21,t32⟩ ⟨8,(by decide),(by decide),(by decide),t33,s6⟩

private theorem case907 : WordExcluded 13388 := by
  intro v L fits
  exact obstruction21 L (fits 0) (fits 1) (fits 2) (fits 3) (fits 4) (fits 5) (fits 8) (fits 9) (fits 12) (fits 13)

private theorem obstruction22 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = false) (s1 : v 1 2 3 = false) (s2 : v 2 3 4 = true) (s3 : v 3 4 5 = true) (s4 : v 4 5 6 = false) (s5 : v 5 6 7 = false) (s6 : v 8 9 10 = false) (s7 : v 9 10 11 = false) (s8 : v 11 12 13 = false) (s9 : v 12 13 14 = false) (s10 : v 13 14 15 = false) : False := by
  have t0 : v 2 3 5 = true := by
    cases alt : v 2 3 5 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide)) s2 alt s3)
  have t1 : v 4 5 8 = false := by
    cases alt : v 4 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=5) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t2 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s4 alt s5)
  have t3 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),s4,alt,L.central.2.2.1,s6⟩)
  have t4 : v 7 10 11 = false := by
    cases alt : v 7 10 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=7) (b:=10) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s6,s7⟩)
  have t5 : v 10 11 15 = true := by
    cases alt : v 10 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=15) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s6,s7,alt⟩)
  have t6 : v 5 8 9 = true := by
    cases alt : v 5 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t1,alt,s6,s7⟩)
  have t7 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s6,s7⟩)
  have t8 : v 4 6 8 = true := by
    cases alt : v 4 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s6,s7⟩)
  have t9 : v 3 11 12 = true := by
    cases alt : v 3 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s8,s9,s10⟩)
  have t10 : v 6 11 12 = true := by
    cases alt : v 6 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=6) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s8,s9,s10⟩)
  have t11 : v 10 12 13 = true := by
    cases alt : v 10 12 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=10) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t5 ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s9,s10⟩)
  have t12 : v 9 10 12 = true := by
    cases alt : v 9 10 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=6) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t10 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s6,alt⟩)
  have t13 : v 3 5 6 = false := by
    cases alt : v 3 5 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,5,(by decide),(by decide),(by decide),(by decide),t0,alt,t3⟩)
  have t14 : v 6 7 10 = true := by
    cases alt : v 6 7 10 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t13,s5,alt,t4⟩)
  have t15 : v 3 7 11 = false := by
    cases alt : v 3 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=7) (d:=7) (z:=11) (by decide) (by decide) alt ⟨5,6,(by decide),(by decide),(by decide),(by decide),t13,s5,t7⟩)
  have t16 : v 7 11 15 = true := by
    cases alt : v 7 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=11) (f:=15) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t13,s5,t7,alt⟩)
  have t17 : v 3 4 6 = false := by
    cases alt : v 3 4 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,alt,t8⟩)
  have t18 : v 6 7 12 = true := by
    cases alt : v 6 7 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=11) (d:=7) (z:=12) (by decide) (by decide) t9 ⟨4,6,(by decide),(by decide),(by decide),(by decide),t17,t2,alt⟩)
  have t19 : v 7 10 12 = false := by
    cases alt : v 7 10 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=6) (d:=12) (e:=13) ⟨7,10,(by decide),(by decide),(by decide),(by decide),t14,alt,t11⟩)
  have t20 : v 5 9 10 = false := by
    cases alt : v 5 9 10 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=12) (e:=13) ⟨9,10,(by decide),(by decide),(by decide),(by decide),alt,t12,t11⟩)
  have t21 : v 2 3 7 = true := by
    cases alt : v 2 3 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=7) (f:=11) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,alt,t15⟩)
  have t22 : v 7 12 13 = true := by
    cases alt : v 7 12 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t16 ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s9,s10⟩)
  have t23 : v 0 3 4 = true := by
    cases alt : v 0 3 4 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=7) (f:=11) ⟨3,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t17,t2,t7⟩)
  have t24 : v 8 9 13 = true := by
    cases alt : v 8 9 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=6) (c:=12) (d:=9) (z:=13) ⟨7,(by decide),(by decide),(by decide),t18,t22⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.1,alt⟩)
  have t25 : v 1 2 5 = true := by
    cases alt : v 1 2 5 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=0) (c:=4) (d:=2) (z:=5) ⟨3,(by decide),(by decide),(by decide),t23,s3⟩ ⟨1,(by decide),(by decide),(by decide),s0,alt⟩)
  have t26 : v 5 9 13 = true := by
    cases alt : v 5 9 13 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=5) (b:=8) (c:=9) (d:=13) (by decide) (by decide) (by decide)) t6 alt t24)
  have t27 : v 9 13 14 = false := by
    cases alt : v 9 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=13) (e:=14) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t6,t24,alt⟩)
  have t28 : v 2 5 6 = false := by
    cases alt : v 2 5 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=1) (d:=6) (e:=8) ⟨2,5,(by decide),(by decide),(by decide),(by decide),t25,alt,t3⟩)
  have t29 : v 2 5 9 = false := by
    cases alt : v 2 5 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=1) (d:=9) (e:=13) ⟨2,5,(by decide),(by decide),(by decide),(by decide),t25,alt,t26⟩)
  have t30 : v 10 12 15 = false := by
    cases alt : v 10 12 15 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=9) (c:=12) (d:=14) (z:=15) ⟨10,(by decide),(by decide),(by decide),t12,alt⟩ ⟨13,(by decide),(by decide),(by decide),t27,s10⟩)
  have t31 : v 2 3 11 = false := by
    cases alt : v 2 3 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=2) (b:=3) (d:=7) (z:=11) (by decide) (by decide) alt ⟨5,6,(by decide),(by decide),(by decide),(by decide),t28,s5,t7⟩)
  have t32 : v 3 7 10 = false := by
    cases alt : v 3 7 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=7) (d:=9) (z:=10) ⟨3,(by decide),(by decide),(by decide),t21,alt⟩ ⟨5,(by decide),(by decide),(by decide),t29,t20⟩)
  have t33 : v 3 11 15 = false := by
    cases alt : v 3 11 15 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=11) (d:=12) (z:=15) (by decide) (by decide) alt ⟨7,10,(by decide),(by decide),(by decide),(by decide),t32,t19,t30⟩)
  exact L.noNeg (a:=0) (e:=11) (f:=15) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,t31,t33⟩

private theorem case7 : WordExcluded 1100 := by
  intro v L fits
  exact obstruction22 L (fits 0) (fits 1) (fits 2) (fits 3) (fits 4) (fits 5) (fits 8) (fits 9) (fits 11) (fits 12) (fits 13)

private theorem obstruction23 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 1 2 3 = true) (s2 : v 2 3 4 = false) (s3 : v 3 4 5 = false) (s4 : v 4 5 6 = false) (s5 : v 5 6 7 = true) (s6 : v 8 9 10 = false) (s7 : v 9 10 11 = false) (s8 : v 10 11 12 = true) (s9 : v 11 12 13 = true) (s10 : v 12 13 14 = false) (s11 : v 13 14 15 = false) : False := by
  have t0 : v 2 3 9 = false := by
    cases alt : v 2 3 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=9) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t1 : v 5 6 11 = true := by
    cases alt : v 5 6 11 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=6) (f:=11) ⟨3,4,5,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,s4,alt⟩)
  have t2 : v 5 6 12 = true := by
    cases alt : v 5 6 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=6) (f:=12) ⟨3,4,5,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,s4,alt⟩)
  have t3 : v 5 6 15 = true := by
    cases alt : v 5 6 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=6) (f:=15) ⟨3,4,5,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,s4,alt⟩)
  have t4 : v 5 7 8 = true := by
    cases alt : v 5 7 8 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=5) (b:=6) (c:=7) (d:=8) (by decide) (by decide) (by decide)) s5 alt L.central.1)
  have t5 : v 2 7 8 = true := by
    cases alt : v 2 7 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨7,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.2,s6,s7⟩)
  have t6 : v 5 8 9 = true := by
    cases alt : v 5 8 9 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=5) (b:=6) (d:=10) (z:=11) (by decide) (by decide) t1 ⟨8,9,(by decide),(by decide),(by decide),(by decide),alt,s6,s7⟩)
  have t7 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s6,s7⟩)
  have t8 : v 2 6 8 = true := by
    cases alt : v 2 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s6,s7⟩)
  have t9 : v 6 11 12 = false := by
    cases alt : v 6 11 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=12) (e:=13) ⟨6,11,(by decide),(by decide),(by decide),(by decide),t1,alt,s9⟩)
  have t10 : v 4 5 8 = true := by
    cases alt : v 4 5 8 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=2) (b:=7) (d:=5) (z:=8) (by decide) (by decide) t5 ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t11 : v 4 8 9 = true := by
    cases alt : v 4 8 9 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=4) (b:=5) (c:=8) (d:=9) (by decide) (by decide) (by decide)) t10 alt t6)
  have t12 : v 8 9 13 = false := by
    cases alt : v 8 9 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=4) (d:=9) (e:=13) ⟨5,8,(by decide),(by decide),(by decide),(by decide),t10,t6,alt⟩)
  have t13 : v 8 9 14 = false := by
    cases alt : v 8 9 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=4) (d:=9) (e:=14) ⟨5,8,(by decide),(by decide),(by decide),(by decide),t10,t6,alt⟩)
  have t14 : v 6 7 12 = false := by
    cases alt : v 6 7 12 with
    | false => rfl
    | true => exact False.elim (packet3p (L.packet (a:=6) (b:=7) (c:=11) (d:=12) (by decide) (by decide) (by decide)) t7 alt t9)
  have t15 : v 1 2 6 = false := by
    cases alt : v 1 2 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=6) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t8⟩)
  have t16 : v 7 11 12 = false := by
    cases alt : v 7 11 12 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=7) (c:=12) (d:=9) (z:=13) ⟨11,(by decide),(by decide),(by decide),alt,s9⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.2,t12⟩)
  have t17 : v 7 12 13 = true := by
    cases alt : v 7 12 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=6) (e:=14) (f:=15) ⟨7,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),t14,alt,s10,s11⟩)
  have t18 : v 2 6 7 = true := by
    cases alt : v 2 6 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=11) (f:=12) ⟨2,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t15,alt,t7,t16⟩)
  have t19 : v 9 10 13 = true := by
    cases alt : v 9 10 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=12) (d:=10) (z:=13) (by decide) (by decide) t17 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s6,alt⟩)
  have t20 : v 4 5 7 = true := by
    cases alt : v 4 5 7 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=2) (b:=6) (d:=5) (z:=7) (by decide) (by decide) t18 ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t21 : v 3 4 8 = true := by
    cases alt : v 3 4 8 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=2) (c:=7) (d:=4) (z:=8) ⟨6,(by decide),(by decide),(by decide),t18,L.central.1⟩ ⟨3,(by decide),(by decide),(by decide),s2,alt⟩)
  have t22 : v 3 4 9 = true := by
    cases alt : v 3 4 9 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=2) (c:=7) (d:=4) (z:=9) ⟨6,(by decide),(by decide),(by decide),t18,L.central.2.1⟩ ⟨3,(by decide),(by decide),(by decide),s2,alt⟩)
  have t23 : v 4 9 10 = false := by
    cases alt : v 4 9 10 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=10) (e:=13) ⟨4,9,(by decide),(by decide),(by decide),(by decide),t22,alt,t19⟩)
  have t24 : v 5 7 11 = false := by
    cases alt : v 5 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=4) (c:=7) (d:=10) (z:=11) ⟨5,(by decide),(by decide),(by decide),t20,alt⟩ ⟨9,(by decide),(by decide),(by decide),t23,s7⟩)
  have t25 : v 0 3 4 = false := by
    cases alt : v 0 3 4 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=8) (e:=9) ⟨3,4,(by decide),(by decide),(by decide),(by decide),alt,t21,t11⟩)
  have t26 : v 5 11 12 = false := by
    cases alt : v 5 11 12 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=5) (b:=7) (c:=11) (d:=12) (by decide) (by decide) (by decide)) t24 alt t16)
  have t27 : v 11 12 15 = true := by
    cases alt : v 11 12 15 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=5) (b:=6) (d:=12) (z:=15) (by decide) (by decide) t3 ⟨7,11,(by decide),(by decide),(by decide),(by decide),t24,t16,alt⟩)
  have t28 : v 1 2 5 = false := by
    cases alt : v 1 2 5 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=0) (c:=2) (d:=4) (z:=5) ⟨1,(by decide),(by decide),(by decide),s0,alt⟩ ⟨3,(by decide),(by decide),(by decide),t25,s3⟩)
  have t29 : v 10 13 14 = true := by
    cases alt : v 10 13 14 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=10) (c:=12) (d:=14) (z:=15) ⟨11,(by decide),(by decide),(by decide),s8,t27⟩ ⟨13,(by decide),(by decide),(by decide),alt,s11⟩)
  have t30 : v 2 5 7 = true := by
    cases alt : v 2 5 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=11) (f:=12) ⟨2,5,7,(by decide),(by decide),(by decide),(by decide),(by decide),t28,alt,t24,t16⟩)
  have t31 : v 7 10 13 = false := by
    cases alt : v 7 10 13 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=7) (c:=13) (d:=9) (z:=14) ⟨10,(by decide),(by decide),(by decide),alt,t29⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.2,t13⟩)
  have t32 : v 3 9 10 = false := by
    cases alt : v 3 9 10 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=13) (e:=14) ⟨9,10,(by decide),(by decide),(by decide),(by decide),alt,t19,t29⟩)
  have t33 : v 0 2 5 = false := by
    cases alt : v 0 2 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=7) (e:=8) ⟨2,5,(by decide),(by decide),(by decide),(by decide),alt,t30,t4⟩)
  have t34 : v 5 7 10 = false := by
    cases alt : v 5 7 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=7) (d:=9) (z:=10) ⟨5,(by decide),(by decide),(by decide),t30,alt⟩ ⟨3,(by decide),(by decide),(by decide),t0,t32⟩)
  have t35 : v 6 12 13 = false := by
    cases alt : v 6 12 13 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=5) (c:=12) (d:=10) (z:=13) ⟨6,(by decide),(by decide),(by decide),t2,alt⟩ ⟨7,(by decide),(by decide),(by decide),t34,t31⟩)
  have t36 : v 2 5 11 = false := by
    cases alt : v 2 5 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=2) (b:=5) (d:=10) (z:=11) (by decide) (by decide) alt ⟨3,9,(by decide),(by decide),(by decide),(by decide),t0,t32,s7⟩)
  have t37 : v 0 6 12 = false := by
    cases alt : v 0 6 12 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=0) (b:=6) (d:=11) (z:=12) (by decide) (by decide) alt ⟨2,5,(by decide),(by decide),(by decide),(by decide),t33,t36,t26⟩)
  exact L.noNeg (a:=0) (e:=14) (f:=15) ⟨6,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),t37,t35,s10,s11⟩

private theorem case200 : WordExcluded 3171 := by
  intro v L fits
  exact obstruction23 L (fits 0) (fits 1) (fits 2) (fits 3) (fits 4) (fits 5) (fits 8) (fits 9) (fits 10) (fits 11) (fits 12) (fits 13)

private theorem obstruction24 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 1 2 3 = true) (s2 : v 4 5 6 = false) (s3 : v 5 6 7 = false) (s4 : v 8 9 10 = false) (s5 : v 9 10 11 = false) (s6 : v 12 13 14 = true) (s7 : v 13 14 15 = true) : False := by
  have t0 : v 2 3 5 = false := by
    cases alt : v 2 3 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=5) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t1 : v 2 3 8 = false := by
    cases alt : v 2 3 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t2 : v 2 3 12 = false := by
    cases alt : v 2 3 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=12) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t3 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s2 alt s3)
  have t4 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),s2,alt,L.central.2.2.1,s4⟩)
  have t5 : v 10 11 13 = true := by
    cases alt : v 10 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=13) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s4,s5,alt⟩)
  have t6 : v 6 9 10 = false := by
    cases alt : v 6 9 10 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=6) (b:=8) (c:=9) (d:=10) (by decide) (by decide) (by decide)) L.central.2.2.1 alt s4)
  have t7 : v 3 8 9 = true := by
    cases alt : v 3 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨3,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t1,alt,s4,s5⟩)
  have t8 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s4,s5⟩)
  have t9 : v 2 6 8 = true := by
    cases alt : v 2 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s4,s5⟩)
  have t10 : v 5 6 9 = true := by
    cases alt : v 5 6 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,6,9,(by decide),(by decide),(by decide),(by decide),(by decide),s2,alt,t6,s5⟩)
  have t11 : v 3 12 13 = false := by
    cases alt : v 3 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s6,s7⟩)
  have t12 : v 7 12 13 = false := by
    cases alt : v 7 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=7) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s6,s7⟩)
  have t13 : v 9 12 13 = false := by
    cases alt : v 9 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s6,s7⟩)
  have t14 : v 11 13 14 = false := by
    cases alt : v 11 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=10) (d:=14) (e:=15) ⟨11,13,(by decide),(by decide),(by decide),(by decide),t5,alt,s7⟩)
  have t15 : v 3 5 6 = true := by
    cases alt : v 3 5 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=7) (f:=11) ⟨3,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),t0,alt,s3,t8⟩)
  have t16 : v 7 11 13 = true := by
    cases alt : v 7 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=13) (f:=14) ⟨6,7,11,(by decide),(by decide),(by decide),(by decide),(by decide),t3,t8,alt,t14⟩)
  have t17 : v 3 5 8 = true := by
    cases alt : v 3 5 8 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=3) (b:=5) (c:=6) (d:=8) (by decide) (by decide) (by decide)) t15 alt t4)
  have t18 : v 1 4 5 = true := by
    cases alt : v 1 4 5 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=7) (f:=11) ⟨4,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s2,s3,t8⟩)
  have t19 : v 7 11 14 = true := by
    cases alt : v 7 11 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=11) (f:=14) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,t8,alt⟩)
  have t20 : v 1 2 6 = false := by
    cases alt : v 1 2 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=6) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t9⟩)
  have t21 : v 6 9 12 = false := by
    cases alt : v 6 9 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=9) (e:=12) ⟨5,6,(by decide),(by decide),(by decide),(by decide),t15,t10,alt⟩)
  have t22 : v 6 7 12 = true := by
    cases alt : v 6 7 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=12) (f:=13) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,alt,t12⟩)
  have t23 : v 8 9 12 = true := by
    cases alt : v 8 9 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=12) (z:=13) (by decide) (by decide) t16 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,alt,t13⟩)
  have t24 : v 5 8 9 = false := by
    cases alt : v 5 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=9) (e:=12) ⟨5,8,(by decide),(by decide),(by decide),(by decide),t17,alt,t23⟩)
  have t25 : v 7 9 12 = false := by
    cases alt : v 7 9 12 with
    | false => rfl
    | true => exact False.elim (packet0m (L.packet (a:=6) (b:=7) (c:=9) (d:=12) (by decide) (by decide) (by decide)) t22 t21 alt)
  have t26 : v 9 12 15 = false := by
    cases alt : v 9 12 15 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=12) (e:=15) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t7,t23,alt⟩)
  have t27 : v 2 5 8 = true := by
    cases alt : v 2 5 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨5,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t24,s4,s5⟩)
  have t28 : v 4 5 8 = true := by
    cases alt : v 4 5 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t24,s4,s5⟩)
  have t29 : v 11 14 15 = false := by
    cases alt : v 11 14 15 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=7) (c:=14) (d:=12) (z:=15) ⟨11,(by decide),(by decide),(by decide),t19,alt⟩ ⟨9,(by decide),(by decide),(by decide),t25,t26⟩)
  have t30 : v 7 13 14 = false := by
    cases alt : v 7 13 14 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=7) (c:=14) (d:=12) (z:=15) ⟨13,(by decide),(by decide),(by decide),alt,s7⟩ ⟨9,(by decide),(by decide),(by decide),t25,t26⟩)
  have t31 : v 6 13 14 = false := by
    cases alt : v 6 13 14 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=6) (c:=14) (d:=12) (z:=15) ⟨13,(by decide),(by decide),(by decide),alt,s7⟩ ⟨9,(by decide),(by decide),(by decide),t21,t26⟩)
  have t32 : v 1 2 5 = false := by
    cases alt : v 1 2 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=5) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t27⟩)
  have t33 : v 0 1 4 = false := by
    cases alt : v 0 1 4 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=5) (e:=8) ⟨1,4,(by decide),(by decide),(by decide),(by decide),alt,t18,t28⟩)
  have t34 : v 6 7 13 = true := by
    cases alt : v 6 7 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=13) (f:=14) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,alt,t30⟩)
  have t35 : v 2 5 6 = true := by
    cases alt : v 2 5 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=7) (f:=11) ⟨2,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),t32,alt,s3,t8⟩)
  have t36 : v 2 6 7 = false := by
    cases alt : v 2 6 7 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=7) (d:=12) (z:=13) ⟨6,(by decide),(by decide),(by decide),alt,t34⟩ ⟨3,(by decide),(by decide),(by decide),t2,t11⟩)
  have t37 : v 5 6 13 = false := by
    cases alt : v 5 6 13 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=6) (d:=12) (z:=13) ⟨5,(by decide),(by decide),(by decide),t35,alt⟩ ⟨3,(by decide),(by decide),(by decide),t2,t11⟩)
  have t38 : v 1 4 11 = false := by
    cases alt : v 1 4 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=1) (b:=4) (d:=7) (z:=11) (by decide) (by decide) alt ⟨2,6,(by decide),(by decide),(by decide),(by decide),t20,t36,t8⟩)
  have t39 : v 4 11 14 = false := by
    cases alt : v 4 11 14 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=4) (b:=11) (d:=13) (z:=14) (by decide) (by decide) alt ⟨5,6,(by decide),(by decide),(by decide),(by decide),s2,t37,t31⟩)
  exact L.noNeg (a:=0) (e:=14) (f:=15) ⟨1,4,11,(by decide),(by decide),(by decide),(by decide),(by decide),t33,t38,t39,t29⟩

private theorem case906 : WordExcluded 13387 := by
  intro v L fits
  exact obstruction24 L (fits 0) (fits 1) (fits 4) (fits 5) (fits 8) (fits 9) (fits 12) (fits 13)

private theorem obstruction25 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 2 3 4 = true) (s2 : v 3 4 5 = true) (s3 : v 4 5 6 = false) (s4 : v 5 6 7 = false) (s5 : v 8 9 10 = false) (s6 : v 9 10 11 = false) (s7 : v 12 13 14 = true) (s8 : v 13 14 15 = true) : False := by
  have t0 : v 2 4 5 = true := by
    cases alt : v 2 4 5 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide)) s1 alt s2)
  have t1 : v 2 3 5 = true := by
    cases alt : v 2 3 5 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide)) s1 alt s2)
  have t2 : v 4 5 8 = false := by
    cases alt : v 4 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=5) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s1,s2,alt⟩)
  have t3 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s3 alt s4)
  have t4 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),s3,alt,L.central.2.2.1,s5⟩)
  have t5 : v 10 11 13 = true := by
    cases alt : v 10 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=13) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s5,s6,alt⟩)
  have t6 : v 6 9 10 = false := by
    cases alt : v 6 9 10 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=6) (b:=8) (c:=9) (d:=10) (by decide) (by decide) (by decide)) L.central.2.2.1 alt s5)
  have t7 : v 5 8 9 = true := by
    cases alt : v 5 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t2,alt,s5,s6⟩)
  have t8 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s5,s6⟩)
  have t9 : v 2 6 8 = true := by
    cases alt : v 2 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s5,s6⟩)
  have t10 : v 4 6 8 = true := by
    cases alt : v 4 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s5,s6⟩)
  have t11 : v 5 12 13 = false := by
    cases alt : v 5 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s7,s8⟩)
  have t12 : v 7 12 13 = false := by
    cases alt : v 7 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=7) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s7,s8⟩)
  have t13 : v 9 12 13 = false := by
    cases alt : v 9 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s7,s8⟩)
  have t14 : v 11 13 14 = false := by
    cases alt : v 11 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=10) (d:=14) (e:=15) ⟨11,13,(by decide),(by decide),(by decide),(by decide),t5,alt,s8⟩)
  have t15 : v 1 2 4 = false := by
    cases alt : v 1 2 4 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=4) (e:=5) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t0⟩)
  have t16 : v 3 5 6 = false := by
    cases alt : v 3 5 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,5,(by decide),(by decide),(by decide),(by decide),t1,alt,t4⟩)
  have t17 : v 2 4 6 = true := by
    cases alt : v 2 4 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=7) (f:=11) ⟨2,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),t15,alt,t3,t8⟩)
  have t18 : v 7 11 13 = true := by
    cases alt : v 7 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=13) (f:=14) ⟨6,7,11,(by decide),(by decide),(by decide),(by decide),(by decide),t3,t8,alt,t14⟩)
  have t19 : v 7 11 14 = true := by
    cases alt : v 7 11 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=11) (f:=14) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t16,s4,t8,alt⟩)
  have t20 : v 2 4 8 = true := by
    cases alt : v 2 4 8 with
    | true => rfl
    | false => exact False.elim (packet3m (L.packet (a:=2) (b:=4) (c:=6) (d:=8) (by decide) (by decide) (by decide)) t17 alt t9)
  have t21 : v 3 4 6 = false := by
    cases alt : v 3 4 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s1,alt,t10⟩)
  have t22 : v 6 7 12 = true := by
    cases alt : v 6 7 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=12) (f:=13) ⟨4,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t21,t3,alt,t12⟩)
  have t23 : v 8 9 12 = true := by
    cases alt : v 8 9 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=12) (z:=13) (by decide) (by decide) t18 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,alt,t13⟩)
  have t24 : v 4 8 9 = false := by
    cases alt : v 4 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=12) ⟨4,8,(by decide),(by decide),(by decide),(by decide),t20,alt,t23⟩)
  have t25 : v 1 3 4 = true := by
    cases alt : v 1 3 4 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=7) (f:=11) ⟨3,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t21,t3,t8⟩)
  have t26 : v 4 6 9 = true := by
    cases alt : v 4 6 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨4,6,9,(by decide),(by decide),(by decide),(by decide),(by decide),t21,alt,t6,s6⟩)
  have t27 : v 1 5 8 = false := by
    cases alt : v 1 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=1) (d:=9) (e:=12) ⟨5,8,(by decide),(by decide),(by decide),(by decide),alt,t7,t23⟩)
  have t28 : v 2 5 8 = false := by
    cases alt : v 2 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=12) ⟨5,8,(by decide),(by decide),(by decide),(by decide),alt,t7,t23⟩)
  have t29 : v 9 12 15 = false := by
    cases alt : v 9 12 15 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=12) (e:=15) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t7,t23,alt⟩)
  have t30 : v 3 4 8 = true := by
    cases alt : v 3 4 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨4,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t24,s5,s6⟩)
  have t31 : v 0 1 3 = false := by
    cases alt : v 0 1 3 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=4) (e:=5) ⟨1,3,(by decide),(by decide),(by decide),(by decide),alt,t25,s2⟩)
  have t32 : v 1 2 5 = true := by
    cases alt : v 1 2 5 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=1) (c:=4) (d:=5) (z:=8) ⟨3,(by decide),(by decide),(by decide),t25,t30⟩ ⟨2,(by decide),(by decide),(by decide),alt,t28⟩)
  have t33 : v 6 9 12 = false := by
    cases alt : v 6 9 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=12) ⟨4,6,(by decide),(by decide),(by decide),(by decide),t17,t26,alt⟩)
  have t34 : v 1 5 6 = false := by
    cases alt : v 1 5 6 with
    | false => rfl
    | true => exact False.elim (packet2m (L.packet (a:=1) (b:=5) (c:=6) (d:=8) (by decide) (by decide) (by decide)) alt t27 t4)
  have t35 : v 6 13 14 = false := by
    cases alt : v 6 13 14 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=6) (c:=14) (d:=12) (z:=15) ⟨13,(by decide),(by decide),(by decide),alt,s8⟩ ⟨9,(by decide),(by decide),(by decide),t33,t29⟩)
  have t36 : v 2 5 12 = false := by
    cases alt : v 2 5 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=5) (e:=12) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,t32,alt⟩)
  have t37 : v 7 9 12 = false := by
    cases alt : v 7 9 12 with
    | false => rfl
    | true => exact False.elim (packet0m (L.packet (a:=6) (b:=7) (c:=9) (d:=12) (by decide) (by decide) (by decide)) t22 t33 alt)
  have t38 : v 1 3 11 = false := by
    cases alt : v 1 3 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=1) (b:=3) (d:=7) (z:=11) (by decide) (by decide) alt ⟨5,6,(by decide),(by decide),(by decide),(by decide),t34,s4,t8⟩)
  have t39 : v 4 6 13 = false := by
    cases alt : v 4 6 13 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=6) (d:=12) (z:=13) ⟨4,(by decide),(by decide),(by decide),t17,alt⟩ ⟨5,(by decide),(by decide),(by decide),t36,t11⟩)
  have t40 : v 11 14 15 = false := by
    cases alt : v 11 14 15 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=7) (c:=14) (d:=12) (z:=15) ⟨11,(by decide),(by decide),(by decide),t19,alt⟩ ⟨9,(by decide),(by decide),(by decide),t37,t29⟩)
  have t41 : v 3 11 14 = true := by
    cases alt : v 3 11 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=14) (f:=15) ⟨1,3,11,(by decide),(by decide),(by decide),(by decide),(by decide),t31,t38,alt,t40⟩)
  exact L.apart35 (a:=3) (b:=11) (d:=13) (z:=14) (by decide) (by decide) t41 ⟨4,6,(by decide),(by decide),(by decide),(by decide),t21,t39,t35⟩

private theorem case908 : WordExcluded 13389 := by
  intro v L fits
  exact obstruction25 L (fits 0) (fits 2) (fits 3) (fits 4) (fits 5) (fits 8) (fits 9) (fits 12) (fits 13)

private theorem obstruction26 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 1 2 3 = true) (s2 : v 2 3 4 = false) (s3 : v 3 4 5 = false) (s4 : v 5 6 7 = false) (s5 : v 8 9 10 = false) (s6 : v 9 10 11 = false) (s7 : v 12 13 14 = true) (s8 : v 13 14 15 = true) : False := by
  have t0 : v 2 3 5 = false := by
    cases alt : v 2 3 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=5) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t1 : v 2 3 8 = false := by
    cases alt : v 2 3 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t2 : v 2 3 12 = false := by
    cases alt : v 2 3 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=12) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t3 : v 7 10 11 = false := by
    cases alt : v 7 10 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=7) (b:=10) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s5,s6⟩)
  have t4 : v 2 7 8 = true := by
    cases alt : v 2 7 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨7,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.2,s5,s6⟩)
  have t5 : v 10 11 13 = true := by
    cases alt : v 10 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=13) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s5,s6,alt⟩)
  have t6 : v 3 8 9 = true := by
    cases alt : v 3 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨3,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t1,alt,s5,s6⟩)
  have t7 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s5,s6⟩)
  have t8 : v 2 6 8 = true := by
    cases alt : v 2 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s5,s6⟩)
  have t9 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=5) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s5,s6⟩)
  have t10 : v 3 12 13 = false := by
    cases alt : v 3 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s7,s8⟩)
  have t11 : v 8 12 13 = false := by
    cases alt : v 8 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=8) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s7,s8⟩)
  have t12 : v 9 12 13 = false := by
    cases alt : v 9 12 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s7,s8⟩)
  have t13 : v 11 13 14 = false := by
    cases alt : v 11 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=10) (d:=14) (e:=15) ⟨11,13,(by decide),(by decide),(by decide),(by decide),t5,alt,s8⟩)
  have t14 : v 3 5 6 = true := by
    cases alt : v 3 5 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=7) (f:=11) ⟨3,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),t0,alt,s4,t7⟩)
  have t15 : v 4 5 8 = true := by
    cases alt : v 4 5 8 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=2) (b:=7) (d:=5) (z:=8) (by decide) (by decide) t4 ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t16 : v 5 7 11 = false := by
    cases alt : v 5 7 11 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=5) (b:=6) (c:=7) (d:=11) (by decide) (by decide) (by decide)) s4 alt t7)
  have t17 : v 7 11 13 = true := by
    cases alt : v 7 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=5) (e:=13) (f:=14) ⟨6,7,11,(by decide),(by decide),(by decide),(by decide),(by decide),s4,t7,alt,t13⟩)
  have t18 : v 1 2 6 = false := by
    cases alt : v 1 2 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=6) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t8⟩)
  have t19 : v 6 8 12 = false := by
    cases alt : v 6 8 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=8) (e:=12) ⟨5,6,(by decide),(by decide),(by decide),(by decide),t14,t9,alt⟩)
  have t20 : v 8 9 12 = true := by
    cases alt : v 8 9 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=12) (z:=13) (by decide) (by decide) t17 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,alt,t12⟩)
  have t21 : v 5 8 9 = false := by
    cases alt : v 5 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=4) (d:=9) (e:=12) ⟨5,8,(by decide),(by decide),(by decide),(by decide),t15,alt,t20⟩)
  have t22 : v 4 5 7 = true := by
    cases alt : v 4 5 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=7) (f:=11) ⟨3,4,5,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,alt,t16⟩)
  have t23 : v 9 10 13 = true := by
    cases alt : v 9 10 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=10) (z:=13) (by decide) (by decide) t17 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s5,alt⟩)
  have t24 : v 0 3 8 = false := by
    cases alt : v 0 3 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=9) (e:=12) ⟨3,8,(by decide),(by decide),(by decide),(by decide),alt,t6,t20⟩)
  have t25 : v 9 12 15 = false := by
    cases alt : v 9 12 15 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=12) (e:=15) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t6,t20,alt⟩)
  have t26 : v 2 5 8 = true := by
    cases alt : v 2 5 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨5,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t21,s5,s6⟩)
  have t27 : v 10 13 14 = false := by
    cases alt : v 10 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨10,13,(by decide),(by decide),(by decide),(by decide),t23,alt,s8⟩)
  have t28 : v 1 2 5 = false := by
    cases alt : v 1 2 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=5) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t26⟩)
  have t29 : v 2 5 6 = true := by
    cases alt : v 2 5 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=7) (f:=11) ⟨2,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),t28,alt,s4,t7⟩)
  have t30 : v 3 4 8 = true := by
    cases alt : v 3 4 8 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=2) (c:=6) (d:=4) (z:=8) ⟨5,(by decide),(by decide),(by decide),t29,t9⟩ ⟨3,(by decide),(by decide),(by decide),s2,alt⟩)
  have t31 : v 0 3 4 = false := by
    cases alt : v 0 3 4 with
    | false => rfl
    | true => exact False.elim (packet2m (L.packet (a:=0) (b:=3) (c:=4) (d:=8) (by decide) (by decide) (by decide)) alt t24 t30)
  have t32 : v 4 8 9 = false := by
    cases alt : v 4 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=9) (e:=12) ⟨4,8,(by decide),(by decide),(by decide),(by decide),t30,alt,t20⟩)
  have t33 : v 5 7 10 = false := by
    cases alt : v 5 7 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=4) (c:=7) (d:=9) (z:=10) ⟨5,(by decide),(by decide),(by decide),t22,alt⟩ ⟨8,(by decide),(by decide),(by decide),t32,s5⟩)
  have t34 : v 4 5 11 = false := by
    cases alt : v 4 5 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=4) (b:=5) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),t32,s5,s6⟩)
  have t35 : v 5 11 14 = true := by
    cases alt : v 5 11 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=11) (f:=14) ⟨3,4,5,(by decide),(by decide),(by decide),(by decide),(by decide),t31,s3,t34,alt⟩)
  have t36 : v 7 10 13 = true := by
    cases alt : v 7 10 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=5) (b:=11) (d:=13) (z:=14) (by decide) (by decide) t35 ⟨7,10,(by decide),(by decide),(by decide),(by decide),t33,alt,t27⟩)
  have t37 : v 6 7 10 = false := by
    cases alt : v 6 7 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=6) (c:=10) (d:=12) (z:=13) ⟨7,(by decide),(by decide),(by decide),alt,t36⟩ ⟨8,(by decide),(by decide),(by decide),t19,t11⟩)
  have t38 : v 2 6 7 = true := by
    cases alt : v 2 6 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=10) (f:=11) ⟨2,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t18,alt,t37,t3⟩)
  have t39 : v 7 9 12 = false := by
    cases alt : v 7 9 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=12) ⟨6,7,(by decide),(by decide),(by decide),(by decide),t38,L.central.2.1,alt⟩)
  have t40 : v 6 7 13 = false := by
    cases alt : v 6 7 13 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=7) (d:=12) (z:=13) ⟨6,(by decide),(by decide),(by decide),t38,alt⟩ ⟨3,(by decide),(by decide),(by decide),t2,t10⟩)
  have t41 : v 7 13 14 = false := by
    cases alt : v 7 13 14 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=7) (c:=14) (d:=12) (z:=15) ⟨13,(by decide),(by decide),(by decide),alt,s8⟩ ⟨9,(by decide),(by decide),(by decide),t39,t25⟩)
  exact L.apart35 (a:=5) (b:=11) (d:=13) (z:=14) (by decide) (by decide) t35 ⟨6,7,(by decide),(by decide),(by decide),(by decide),s4,t40,t41⟩

private theorem case911 : WordExcluded 13395 := by
  intro v L fits
  exact obstruction26 L (fits 0) (fits 1) (fits 2) (fits 3) (fits 5) (fits 8) (fits 9) (fits 12) (fits 13)

private theorem obstruction27 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = false) (s1 : v 1 2 3 = false) (s2 : v 2 3 4 = true) (s3 : v 3 4 5 = true) (s4 : v 4 5 6 = false) (s5 : v 5 6 7 = false) (s6 : v 8 9 10 = false) (s7 : v 9 10 11 = false) (s8 : v 10 11 12 = true) (s9 : v 11 12 13 = true) (s10 : v 13 14 15 = true) : False := by
  have t0 : v 2 3 5 = true := by
    cases alt : v 2 3 5 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide)) s2 alt s3)
  have t1 : v 4 5 8 = false := by
    cases alt : v 4 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=5) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,s3,alt⟩)
  have t2 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s4 alt s5)
  have t3 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),s4,alt,L.central.2.2.1,s6⟩)
  have t4 : v 7 10 11 = false := by
    cases alt : v 7 10 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=7) (b:=10) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s6,s7⟩)
  have t5 : v 10 11 13 = true := by
    cases alt : v 10 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=13) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s6,s7,alt⟩)
  have t6 : v 5 8 9 = true := by
    cases alt : v 5 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t1,alt,s6,s7⟩)
  have t7 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s6,s7⟩)
  have t8 : v 3 6 8 = true := by
    cases alt : v 3 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s6,s7⟩)
  have t9 : v 4 6 8 = true := by
    cases alt : v 4 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s6,s7⟩)
  have t10 : v 10 12 13 = true := by
    cases alt : v 10 12 13 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=10) (b:=11) (c:=12) (d:=13) (by decide) (by decide) (by decide)) s8 alt s9)
  have t11 : v 11 13 14 = false := by
    cases alt : v 11 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=10) (d:=14) (e:=15) ⟨11,13,(by decide),(by decide),(by decide),(by decide),t5,alt,s10⟩)
  have t12 : v 3 5 6 = false := by
    cases alt : v 3 5 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,5,(by decide),(by decide),(by decide),(by decide),t0,alt,t3⟩)
  have t13 : v 7 11 13 = true := by
    cases alt : v 7 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=13) (f:=14) ⟨6,7,11,(by decide),(by decide),(by decide),(by decide),(by decide),t2,t7,alt,t11⟩)
  have t14 : v 6 7 10 = true := by
    cases alt : v 6 7 10 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t12,s5,alt,t4⟩)
  have t15 : v 3 6 11 = false := by
    cases alt : v 3 6 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=6) (d:=7) (z:=11) (by decide) (by decide) alt ⟨5,6,(by decide),(by decide),(by decide),(by decide),t12,s5,t7⟩)
  have t16 : v 3 7 11 = false := by
    cases alt : v 3 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=7) (d:=7) (z:=11) (by decide) (by decide) alt ⟨5,6,(by decide),(by decide),(by decide),(by decide),t12,s5,t7⟩)
  have t17 : v 7 11 12 = true := by
    cases alt : v 7 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=11) (f:=12) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t12,s5,t7,alt⟩)
  have t18 : v 3 4 6 = false := by
    cases alt : v 3 4 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s2,alt,t9⟩)
  have t19 : v 7 10 12 = false := by
    cases alt : v 7 10 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=6) (d:=12) (e:=13) ⟨7,10,(by decide),(by decide),(by decide),(by decide),t14,alt,t10⟩)
  have t20 : v 7 12 13 = true := by
    cases alt : v 7 12 13 with
    | true => rfl
    | false => exact False.elim (packet0m (L.packet (a:=7) (b:=11) (c:=12) (d:=13) (by decide) (by decide) (by decide)) t13 alt s9)
  have t21 : v 2 3 6 = true := by
    cases alt : v 2 3 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=6) (f:=11) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,alt,t15⟩)
  have t22 : v 2 3 7 = true := by
    cases alt : v 2 3 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=7) (f:=11) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,alt,t16⟩)
  have t23 : v 9 10 12 = true := by
    cases alt : v 9 10 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t17 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s6,alt⟩)
  have t24 : v 8 9 13 = true := by
    cases alt : v 8 9 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=7) (c:=12) (d:=9) (z:=13) ⟨11,(by decide),(by decide),(by decide),t17,s9⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.2,alt⟩)
  have t25 : v 0 3 4 = true := by
    cases alt : v 0 3 4 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=7) (f:=11) ⟨3,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t18,t2,t7⟩)
  have t26 : v 3 7 12 = false := by
    cases alt : v 3 7 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=12) (e:=13) ⟨3,7,(by decide),(by decide),(by decide),(by decide),t22,alt,t20⟩)
  have t27 : v 6 8 13 = false := by
    cases alt : v 6 8 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=8) (e:=13) ⟨3,6,(by decide),(by decide),(by decide),(by decide),t21,t8,alt⟩)
  have t28 : v 5 9 10 = false := by
    cases alt : v 5 9 10 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=12) (e:=13) ⟨9,10,(by decide),(by decide),(by decide),(by decide),alt,t23,t10⟩)
  have t29 : v 5 9 13 = true := by
    cases alt : v 5 9 13 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=5) (b:=8) (c:=9) (d:=13) (by decide) (by decide) (by decide)) t6 alt t24)
  have t30 : v 5 8 13 = true := by
    cases alt : v 5 8 13 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=5) (b:=8) (c:=9) (d:=13) (by decide) (by decide) (by decide)) t6 alt t24)
  have t31 : v 1 2 5 = true := by
    cases alt : v 1 2 5 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=0) (c:=4) (d:=2) (z:=5) ⟨3,(by decide),(by decide),(by decide),t25,s3⟩ ⟨1,(by decide),(by decide),(by decide),s0,alt⟩)
  have t32 : v 2 5 9 = false := by
    cases alt : v 2 5 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=1) (d:=9) (e:=13) ⟨2,5,(by decide),(by decide),(by decide),(by decide),t31,alt,t29⟩)
  have t33 : v 8 13 14 = false := by
    cases alt : v 8 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=14) (e:=15) ⟨8,13,(by decide),(by decide),(by decide),(by decide),t30,alt,s10⟩)
  have t34 : v 3 7 10 = false := by
    cases alt : v 3 7 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=7) (d:=9) (z:=10) ⟨3,(by decide),(by decide),(by decide),t22,alt⟩ ⟨5,(by decide),(by decide),(by decide),t32,t28⟩)
  have t35 : v 2 3 11 = false := by
    cases alt : v 2 3 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=2) (b:=3) (d:=10) (z:=11) (by decide) (by decide) alt ⟨5,9,(by decide),(by decide),(by decide),(by decide),t32,t28,s7⟩)
  have t36 : v 3 11 12 = true := by
    cases alt : v 3 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=11) (f:=12) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,t35,alt⟩)
  have t37 : v 3 11 14 = true := by
    cases alt : v 3 11 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=11) (f:=14) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,t35,alt⟩)
  have t38 : v 3 11 15 = true := by
    cases alt : v 3 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=11) (f:=15) ⟨1,2,3,(by decide),(by decide),(by decide),(by decide),(by decide),s0,s1,t35,alt⟩)
  have t39 : v 6 7 12 = true := by
    cases alt : v 6 7 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=11) (d:=7) (z:=12) (by decide) (by decide) t36 ⟨4,6,(by decide),(by decide),(by decide),(by decide),t18,t2,alt⟩)
  have t40 : v 10 12 14 = true := by
    cases alt : v 10 12 14 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=11) (d:=12) (z:=14) (by decide) (by decide) t37 ⟨7,10,(by decide),(by decide),(by decide),(by decide),t34,t19,alt⟩)
  have t41 : v 7 12 14 = false := by
    cases alt : v 7 12 14 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=6) (c:=12) (d:=13) (z:=14) ⟨7,(by decide),(by decide),(by decide),t39,alt⟩ ⟨8,(by decide),(by decide),(by decide),t27,t33⟩)
  have t42 : v 12 14 15 = false := by
    cases alt : v 12 14 15 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=9) (d:=14) (e:=15) ⟨10,12,(by decide),(by decide),(by decide),(by decide),t23,t40,alt⟩)
  exact L.apart35 (a:=3) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t38 ⟨7,12,(by decide),(by decide),(by decide),(by decide),t26,t41,t42⟩

private theorem case757 : WordExcluded 11340 := by
  intro v L fits
  exact obstruction27 L (fits 0) (fits 1) (fits 2) (fits 3) (fits 4) (fits 5) (fits 8) (fits 9) (fits 10) (fits 11) (fits 13)

private theorem obstruction28 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 1 2 3 = true) (s2 : v 4 5 6 = false) (s3 : v 5 6 7 = false) (s4 : v 8 9 10 = false) (s5 : v 9 10 11 = false) (s6 : v 10 11 12 = true) (s7 : v 11 12 13 = true) (s8 : v 13 14 15 = true) : False := by
  have t0 : v 2 3 5 = false := by
    cases alt : v 2 3 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=5) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t1 : v 2 3 8 = false := by
    cases alt : v 2 3 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t2 : v 2 3 9 = false := by
    cases alt : v 2 3 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=3) (e:=9) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,s1,alt⟩)
  have t3 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s2 alt s3)
  have t4 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),s2,alt,L.central.2.2.1,s4⟩)
  have t5 : v 7 10 11 = false := by
    cases alt : v 7 10 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=7) (b:=10) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s4,s5⟩)
  have t6 : v 10 11 13 = true := by
    cases alt : v 10 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=13) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s4,s5,alt⟩)
  have t7 : v 6 9 10 = false := by
    cases alt : v 6 9 10 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=6) (b:=8) (c:=9) (d:=10) (by decide) (by decide) (by decide)) L.central.2.2.1 alt s4)
  have t8 : v 3 8 9 = true := by
    cases alt : v 3 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨3,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t1,alt,s4,s5⟩)
  have t9 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s4,s5⟩)
  have t10 : v 4 6 8 = true := by
    cases alt : v 4 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s4,s5⟩)
  have t11 : v 5 6 9 = true := by
    cases alt : v 5 6 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,6,9,(by decide),(by decide),(by decide),(by decide),(by decide),s2,alt,t7,s5⟩)
  have t12 : v 10 12 13 = true := by
    cases alt : v 10 12 13 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=10) (b:=11) (c:=12) (d:=13) (by decide) (by decide) (by decide)) s6 alt s7)
  have t13 : v 11 13 14 = false := by
    cases alt : v 11 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=10) (d:=14) (e:=15) ⟨11,13,(by decide),(by decide),(by decide),(by decide),t6,alt,s8⟩)
  have t14 : v 3 5 6 = true := by
    cases alt : v 3 5 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=7) (f:=11) ⟨3,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),t0,alt,s3,t9⟩)
  have t15 : v 6 8 13 = false := by
    cases alt : v 6 8 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=8) (e:=13) ⟨5,6,(by decide),(by decide),(by decide),(by decide),t14,t4,alt⟩)
  have t16 : v 6 7 10 = true := by
    cases alt : v 6 7 10 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,alt,t5⟩)
  have t17 : v 5 6 11 = false := by
    cases alt : v 5 6 11 with
    | false => rfl
    | true => exact False.elim (packet2p (L.packet (a:=5) (b:=6) (c:=7) (d:=11) (by decide) (by decide) (by decide)) s3 alt t9)
  have t18 : v 2 4 5 = true := by
    cases alt : v 2 4 5 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=7) (f:=11) ⟨4,5,6,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s2,s3,t9⟩)
  have t19 : v 7 11 12 = true := by
    cases alt : v 7 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=11) (f:=12) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,t9,alt⟩)
  have t20 : v 7 11 14 = true := by
    cases alt : v 7 11 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=11) (f:=14) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,t9,alt⟩)
  have t21 : v 7 11 15 = true := by
    cases alt : v 7 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=11) (f:=15) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),s2,s3,t9,alt⟩)
  have t22 : v 6 9 13 = false := by
    cases alt : v 6 9 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=9) (e:=13) ⟨5,6,(by decide),(by decide),(by decide),(by decide),t14,t11,alt⟩)
  have t23 : v 7 10 12 = false := by
    cases alt : v 7 10 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=6) (d:=12) (e:=13) ⟨7,10,(by decide),(by decide),(by decide),(by decide),t16,alt,t12⟩)
  have t24 : v 6 11 13 = true := by
    cases alt : v 6 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=13) (f:=14) ⟨5,6,11,(by decide),(by decide),(by decide),(by decide),(by decide),s2,t17,alt,t13⟩)
  have t25 : v 1 2 4 = false := by
    cases alt : v 1 2 4 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=4) (e:=5) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t18⟩)
  have t26 : v 9 10 12 = true := by
    cases alt : v 9 10 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t19 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s4,alt⟩)
  have t27 : v 8 9 13 = true := by
    cases alt : v 8 9 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=7) (c:=12) (d:=9) (z:=13) ⟨11,(by decide),(by decide),(by decide),t19,s7⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.2,alt⟩)
  have t28 : v 7 9 13 = false := by
    cases alt : v 7 9 13 with
    | false => rfl
    | true => exact False.elim (packet1m (L.packet (a:=6) (b:=7) (c:=9) (d:=13) (by decide) (by decide) (by decide)) L.central.2.1 t22 alt)
  have t29 : v 6 12 13 = true := by
    cases alt : v 6 12 13 with
    | true => rfl
    | false => exact False.elim (packet0m (L.packet (a:=6) (b:=11) (c:=12) (d:=13) (by decide) (by decide) (by decide)) t24 alt s7)
  have t30 : v 2 4 6 = true := by
    cases alt : v 2 4 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=7) (f:=11) ⟨2,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),t25,alt,t3,t9⟩)
  have t31 : v 3 9 10 = false := by
    cases alt : v 3 9 10 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=12) (e:=13) ⟨9,10,(by decide),(by decide),(by decide),(by decide),alt,t26,t12⟩)
  have t32 : v 3 8 13 = true := by
    cases alt : v 3 8 13 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=3) (b:=8) (c:=9) (d:=13) (by decide) (by decide) (by decide)) t8 alt t27)
  have t33 : v 9 13 14 = false := by
    cases alt : v 9 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=13) (e:=14) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t8,t27,alt⟩)
  have t34 : v 9 13 15 = false := by
    cases alt : v 9 13 15 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=13) (e:=15) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t8,t27,alt⟩)
  have t35 : v 11 12 14 = false := by
    cases alt : v 11 12 14 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=7) (c:=12) (d:=13) (z:=14) ⟨11,(by decide),(by decide),(by decide),t19,alt⟩ ⟨9,(by decide),(by decide),(by decide),t28,t33⟩)
  have t36 : v 11 14 15 = false := by
    cases alt : v 11 14 15 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=7) (c:=14) (d:=13) (z:=15) ⟨11,(by decide),(by decide),(by decide),t20,alt⟩ ⟨9,(by decide),(by decide),(by decide),t28,t34⟩)
  have t37 : v 5 6 12 = false := by
    cases alt : v 5 6 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=12) (e:=13) ⟨5,6,(by decide),(by decide),(by decide),(by decide),t14,alt,t29⟩)
  have t38 : v 0 2 4 = false := by
    cases alt : v 0 2 4 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=6) (e:=8) ⟨2,4,(by decide),(by decide),(by decide),(by decide),alt,t30,t10⟩)
  have t39 : v 4 6 10 = false := by
    cases alt : v 4 6 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=6) (d:=9) (z:=10) ⟨4,(by decide),(by decide),(by decide),t30,alt⟩ ⟨3,(by decide),(by decide),(by decide),t2,t31⟩)
  have t40 : v 2 4 11 = false := by
    cases alt : v 2 4 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=2) (b:=4) (d:=10) (z:=11) (by decide) (by decide) alt ⟨3,9,(by decide),(by decide),(by decide),(by decide),t2,t31,s5⟩)
  have t41 : v 8 13 14 = false := by
    cases alt : v 8 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=14) (e:=15) ⟨8,13,(by decide),(by decide),(by decide),(by decide),t32,alt,s8⟩)
  have t42 : v 4 11 12 = true := by
    cases alt : v 4 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=12) (f:=14) ⟨2,4,11,(by decide),(by decide),(by decide),(by decide),(by decide),t38,t40,alt,t35⟩)
  have t43 : v 4 11 14 = true := by
    cases alt : v 4 11 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=14) (f:=15) ⟨2,4,11,(by decide),(by decide),(by decide),(by decide),(by decide),t38,t40,alt,t36⟩)
  have t44 : v 6 12 14 = true := by
    cases alt : v 6 12 14 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=4) (b:=11) (d:=12) (z:=14) (by decide) (by decide) t43 ⟨5,6,(by decide),(by decide),(by decide),(by decide),s2,t37,alt⟩)
  have t45 : v 6 10 13 = true := by
    cases alt : v 6 10 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=4) (c:=12) (d:=10) (z:=13) ⟨11,(by decide),(by decide),(by decide),t42,s7⟩ ⟨6,(by decide),(by decide),(by decide),t39,alt⟩)
  have t46 : v 12 14 15 = false := by
    cases alt : v 12 14 15 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=6) (c:=14) (d:=13) (z:=15) ⟨12,(by decide),(by decide),(by decide),t44,alt⟩ ⟨9,(by decide),(by decide),(by decide),t22,t34⟩)
  have t47 : v 5 6 10 = false := by
    cases alt : v 5 6 10 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=10) (e:=13) ⟨5,6,(by decide),(by decide),(by decide),(by decide),t14,alt,t45⟩)
  have t48 : v 10 12 14 = true := by
    cases alt : v 10 12 14 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t21 ⟨10,12,(by decide),(by decide),(by decide),(by decide),t23,alt,t46⟩)
  have t49 : v 6 10 12 = true := by
    cases alt : v 6 10 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=4) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t42 ⟨5,6,(by decide),(by decide),(by decide),(by decide),s2,t47,alt⟩)
  exact L.apart44 (a:=6) (c:=12) (d:=13) (z:=14) ⟨10,(by decide),(by decide),(by decide),t49,t48⟩ ⟨8,(by decide),(by decide),(by decide),t15,t41⟩

private theorem case756 : WordExcluded 11339 := by
  intro v L fits
  exact obstruction28 L (fits 0) (fits 1) (fits 4) (fits 5) (fits 8) (fits 9) (fits 10) (fits 11) (fits 13)

private theorem obstruction29 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 1 2 3 = false) (s2 : v 2 3 4 = false) (s3 : v 4 5 6 = false) (s4 : v 5 6 7 = false) (s5 : v 8 9 10 = false) (s6 : v 9 10 11 = false) (s7 : v 11 12 13 = false) (s8 : v 12 13 14 = false) (s9 : v 13 14 15 = false) : False := by
  have t0 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s3 alt s4)
  have t1 : v 4 5 7 = false := by
    cases alt : v 4 5 7 with
    | false => rfl
    | true => exact False.elim (packet2p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s3 alt s4)
  have t2 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),s3,alt,L.central.2.2.1,s5⟩)
  have t3 : v 7 10 11 = false := by
    cases alt : v 7 10 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=7) (b:=10) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s5,s6⟩)
  have t4 : v 10 11 15 = true := by
    cases alt : v 10 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=15) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s5,s6,alt⟩)
  have t5 : v 6 9 10 = false := by
    cases alt : v 6 9 10 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=6) (b:=8) (c:=9) (d:=10) (by decide) (by decide) (by decide)) L.central.2.2.1 alt s5)
  have t6 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s5,s6⟩)
  have t7 : v 2 6 8 = true := by
    cases alt : v 2 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s5,s6⟩)
  have t8 : v 3 6 8 = true := by
    cases alt : v 3 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s5,s6⟩)
  have t9 : v 0 11 12 = true := by
    cases alt : v 0 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t10 : v 1 11 12 = true := by
    cases alt : v 1 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t11 : v 4 11 12 = true := by
    cases alt : v 4 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t12 : v 6 11 12 = true := by
    cases alt : v 6 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=6) (e:=14) (f:=15) ⟨11,12,13,(by decide),(by decide),(by decide),(by decide),(by decide),alt,s7,s8,s9⟩)
  have t13 : v 10 12 13 = true := by
    cases alt : v 10 12 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=10) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t4 ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s8,s9⟩)
  have t14 : v 9 10 12 = true := by
    cases alt : v 9 10 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=6) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t12 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s5,alt⟩)
  have t15 : v 4 7 11 = false := by
    cases alt : v 4 7 11 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=4) (b:=6) (c:=7) (d:=11) (by decide) (by decide) (by decide)) t0 alt t6)
  have t16 : v 6 7 10 = true := by
    cases alt : v 6 7 10 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),s3,s4,alt,t3⟩)
  have t17 : v 7 11 15 = true := by
    cases alt : v 7 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=11) (f:=15) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),s3,s4,t6,alt⟩)
  have t18 : v 1 2 6 = false := by
    cases alt : v 1 2 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=6) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t7⟩)
  have t19 : v 3 4 12 = true := by
    cases alt : v 3 4 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=1) (b:=11) (d:=4) (z:=12) (by decide) (by decide) t10 ⟨2,3,(by decide),(by decide),(by decide),(by decide),s1,s2,alt⟩)
  have t20 : v 6 7 12 = true := by
    cases alt : v 6 7 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=4) (b:=11) (d:=7) (z:=12) (by decide) (by decide) t11 ⟨5,6,(by decide),(by decide),(by decide),(by decide),s3,s4,alt⟩)
  have t21 : v 7 10 12 = false := by
    cases alt : v 7 10 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=6) (d:=12) (e:=13) ⟨7,10,(by decide),(by decide),(by decide),(by decide),t16,alt,t13⟩)
  have t22 : v 3 4 7 = true := by
    cases alt : v 3 4 7 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=7) (f:=11) ⟨2,3,4,(by decide),(by decide),(by decide),(by decide),(by decide),s1,s2,alt,t15⟩)
  have t23 : v 7 12 13 = true := by
    cases alt : v 7 12 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t17 ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s8,s9⟩)
  have t24 : v 2 6 9 = true := by
    cases alt : v 2 6 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=10) (f:=11) ⟨2,6,9,(by decide),(by decide),(by decide),(by decide),(by decide),t18,alt,t5,s6⟩)
  have t25 : v 8 9 13 = true := by
    cases alt : v 8 9 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=6) (c:=12) (d:=9) (z:=13) ⟨7,(by decide),(by decide),(by decide),t20,t23⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.1,alt⟩)
  have t26 : v 3 6 7 = false := by
    cases alt : v 3 6 7 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=3) (d:=12) (e:=13) ⟨6,7,(by decide),(by decide),(by decide),(by decide),alt,t20,t23⟩)
  have t27 : v 5 7 10 = true := by
    cases alt : v 5 7 10 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=4) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t11 ⟨5,7,(by decide),(by decide),(by decide),(by decide),t1,alt,t21⟩)
  have t28 : v 2 3 6 = true := by
    cases alt : v 2 3 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=7) (f:=11) ⟨2,3,6,(by decide),(by decide),(by decide),(by decide),(by decide),s1,alt,t26,t6⟩)
  have t29 : v 2 3 8 = true := by
    cases alt : v 2 3 8 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=2) (b:=3) (c:=6) (d:=8) (by decide) (by decide) (by decide)) t28 alt t8)
  have t30 : v 0 2 3 = false := by
    cases alt : v 0 2 3 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=6) (e:=8) ⟨2,3,(by decide),(by decide),(by decide),(by decide),alt,t28,t8⟩)
  have t31 : v 3 8 9 = false := by
    cases alt : v 3 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=13) ⟨3,8,(by decide),(by decide),(by decide),(by decide),t29,alt,t25⟩)
  have t32 : v 4 7 10 = false := by
    cases alt : v 4 7 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=3) (c:=7) (d:=9) (z:=10) ⟨4,(by decide),(by decide),(by decide),t22,alt⟩ ⟨8,(by decide),(by decide),(by decide),t31,s5⟩)
  have t33 : v 3 5 7 = false := by
    cases alt : v 3 5 7 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=3) (c:=7) (d:=9) (z:=10) ⟨5,(by decide),(by decide),(by decide),alt,t27⟩ ⟨8,(by decide),(by decide),(by decide),t31,s5⟩)
  have t34 : v 3 4 11 = false := by
    cases alt : v 3 4 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=3) (b:=4) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),t31,s5,s6⟩)
  have t35 : v 0 4 7 = true := by
    cases alt : v 0 4 7 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=0) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t9 ⟨4,7,(by decide),(by decide),(by decide),(by decide),alt,t32,t21⟩)
  have t36 : v 1 4 7 = true := by
    cases alt : v 1 4 7 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=1) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t10 ⟨4,7,(by decide),(by decide),(by decide),(by decide),alt,t32,t21⟩)
  have t37 : v 2 3 5 = true := by
    cases alt : v 2 3 5 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=0) (b:=4) (d:=5) (z:=7) (by decide) (by decide) t35 ⟨2,3,(by decide),(by decide),(by decide),(by decide),t30,alt,t33⟩)
  have t38 : v 4 11 15 = true := by
    cases alt : v 4 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=11) (f:=15) ⟨2,3,4,(by decide),(by decide),(by decide),(by decide),(by decide),t30,s2,t34,alt⟩)
  have t39 : v 3 5 6 = false := by
    cases alt : v 3 5 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,5,(by decide),(by decide),(by decide),(by decide),t37,alt,t2⟩)
  have t40 : v 10 12 15 = true := by
    cases alt : v 10 12 15 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=4) (b:=11) (d:=12) (z:=15) (by decide) (by decide) t38 ⟨7,10,(by decide),(by decide),(by decide),(by decide),t32,t21,alt⟩)
  have t41 : v 4 12 13 = true := by
    cases alt : v 4 12 13 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=4) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t38 ⟨12,13,(by decide),(by decide),(by decide),(by decide),alt,s8,s9⟩)
  have t42 : v 5 6 13 = true := by
    cases alt : v 5 6 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=3) (c:=12) (d:=6) (z:=13) ⟨4,(by decide),(by decide),(by decide),t19,t41⟩ ⟨5,(by decide),(by decide),(by decide),t39,alt⟩)
  have t43 : v 9 13 14 = true := by
    cases alt : v 9 13 14 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=9) (c:=12) (d:=14) (z:=15) ⟨10,(by decide),(by decide),(by decide),t14,t40⟩ ⟨13,(by decide),(by decide),(by decide),alt,s9⟩)
  have t44 : v 6 9 13 = false := by
    cases alt : v 6 9 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=13) (e:=14) ⟨6,9,(by decide),(by decide),(by decide),(by decide),t24,alt,t43⟩)
  have t45 : v 2 8 9 = false := by
    cases alt : v 2 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=13) (e:=14) ⟨8,9,(by decide),(by decide),(by decide),(by decide),alt,t25,t43⟩)
  have t46 : v 5 8 9 = false := by
    cases alt : v 5 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=13) (e:=14) ⟨8,9,(by decide),(by decide),(by decide),(by decide),alt,t25,t43⟩)
  have t47 : v 3 6 9 = true := by
    cases alt : v 3 6 9 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=3) (c:=12) (d:=9) (z:=13) ⟨4,(by decide),(by decide),(by decide),t19,t41⟩ ⟨6,(by decide),(by decide),(by decide),alt,t44⟩)
  have t48 : v 2 5 8 = true := by
    cases alt : v 2 5 8 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=2) (c:=6) (d:=8) (z:=9) ⟨3,(by decide),(by decide),(by decide),t28,t47⟩ ⟨5,(by decide),(by decide),(by decide),alt,t46⟩)
  have t49 : v 1 2 5 = false := by
    cases alt : v 1 2 5 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=5) (e:=8) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t48⟩)
  have t50 : v 2 5 6 = true := by
    cases alt : v 2 5 6 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=1) (b:=4) (d:=6) (z:=7) (by decide) (by decide) t36 ⟨2,5,(by decide),(by decide),(by decide),(by decide),t49,alt,s4⟩)
  have t51 : v 5 6 10 = false := by
    cases alt : v 5 6 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=6) (d:=9) (z:=10) ⟨5,(by decide),(by decide),(by decide),t50,alt⟩ ⟨8,(by decide),(by decide),(by decide),t45,s5⟩)
  have t52 : v 6 13 14 = false := by
    cases alt : v 6 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=13) (e:=14) ⟨5,6,(by decide),(by decide),(by decide),(by decide),t50,t42,alt⟩)
  have t53 : v 6 10 12 = true := by
    cases alt : v 6 10 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=4) (d:=10) (z:=12) (by decide) (by decide) t19 ⟨5,6,(by decide),(by decide),(by decide),(by decide),t39,t51,alt⟩)
  exact L.apart44 (a:=6) (c:=12) (d:=14) (z:=15) ⟨10,(by decide),(by decide),(by decide),t53,t40⟩ ⟨13,(by decide),(by decide),(by decide),t52,s9⟩

private theorem case4 : WordExcluded 1097 := by
  intro v L fits
  exact obstruction29 L (fits 0) (fits 1) (fits 2) (fits 4) (fits 5) (fits 8) (fits 9) (fits 11) (fits 12) (fits 13)

private theorem obstruction30 {v : Table} (L : Laws v)
    (s0 : v 0 1 2 = true) (s1 : v 2 3 4 = true) (s2 : v 3 4 5 = true) (s3 : v 4 5 6 = false) (s4 : v 5 6 7 = false) (s5 : v 8 9 10 = false) (s6 : v 9 10 11 = false) (s7 : v 10 11 12 = true) (s8 : v 11 12 13 = true) (s9 : v 13 14 15 = true) : False := by
  have t0 : v 2 4 5 = true := by
    cases alt : v 2 4 5 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide)) s1 alt s2)
  have t1 : v 2 3 5 = true := by
    cases alt : v 2 3 5 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=2) (b:=3) (c:=4) (d:=5) (by decide) (by decide) (by decide)) s1 alt s2)
  have t2 : v 4 5 8 = false := by
    cases alt : v 4 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=5) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s1,s2,alt⟩)
  have t3 : v 4 6 7 = false := by
    cases alt : v 4 6 7 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=4) (b:=5) (c:=6) (d:=7) (by decide) (by decide) (by decide)) s3 alt s4)
  have t4 : v 5 6 8 = true := by
    cases alt : v 5 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=9) (f:=10) ⟨5,6,8,(by decide),(by decide),(by decide),(by decide),(by decide),s3,alt,L.central.2.2.1,s5⟩)
  have t5 : v 7 10 11 = false := by
    cases alt : v 7 10 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=7) (b:=10) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s5,s6⟩)
  have t6 : v 10 11 13 = true := by
    cases alt : v 10 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=7) (e:=11) (f:=13) ⟨8,9,10,(by decide),(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s5,s6,alt⟩)
  have t7 : v 6 9 10 = false := by
    cases alt : v 6 9 10 with
    | false => rfl
    | true => exact False.elim (packet1p (L.packet (a:=6) (b:=8) (c:=9) (d:=10) (by decide) (by decide) (by decide)) L.central.2.2.1 alt s5)
  have t8 : v 5 8 9 = true := by
    cases alt : v 5 8 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨5,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),t2,alt,s5,s6⟩)
  have t9 : v 6 7 11 = false := by
    cases alt : v 6 7 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=6) (b:=7) (d:=10) (z:=11) (by decide) (by decide) alt ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.1,s5,s6⟩)
  have t10 : v 2 6 8 = true := by
    cases alt : v 2 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=2) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s5,s6⟩)
  have t11 : v 4 6 8 = true := by
    cases alt : v 4 6 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=4) (e:=10) (f:=11) ⟨6,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,L.central.2.2.1,s5,s6⟩)
  have t12 : v 10 12 13 = true := by
    cases alt : v 10 12 13 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=10) (b:=11) (c:=12) (d:=13) (by decide) (by decide) (by decide)) s7 alt s8)
  have t13 : v 11 13 14 = false := by
    cases alt : v 11 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=10) (d:=14) (e:=15) ⟨11,13,(by decide),(by decide),(by decide),(by decide),t6,alt,s9⟩)
  have t14 : v 1 2 4 = false := by
    cases alt : v 1 2 4 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=4) (e:=5) ⟨1,2,(by decide),(by decide),(by decide),(by decide),s0,alt,t0⟩)
  have t15 : v 3 5 6 = false := by
    cases alt : v 3 5 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,5,(by decide),(by decide),(by decide),(by decide),t1,alt,t4⟩)
  have t16 : v 4 6 11 = false := by
    cases alt : v 4 6 11 with
    | false => rfl
    | true => exact False.elim (packet2p (L.packet (a:=4) (b:=6) (c:=7) (d:=11) (by decide) (by decide) (by decide)) t3 alt t9)
  have t17 : v 2 4 6 = true := by
    cases alt : v 2 4 6 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=7) (f:=11) ⟨2,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),t14,alt,t3,t9⟩)
  have t18 : v 6 7 10 = true := by
    cases alt : v 6 7 10 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t15,s4,alt,t5⟩)
  have t19 : v 7 11 12 = true := by
    cases alt : v 7 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=11) (f:=12) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t15,s4,t9,alt⟩)
  have t20 : v 7 11 14 = true := by
    cases alt : v 7 11 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=11) (f:=14) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t15,s4,t9,alt⟩)
  have t21 : v 7 11 15 = true := by
    cases alt : v 7 11 15 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=11) (f:=15) ⟨5,6,7,(by decide),(by decide),(by decide),(by decide),(by decide),t15,s4,t9,alt⟩)
  have t22 : v 2 4 8 = true := by
    cases alt : v 2 4 8 with
    | true => rfl
    | false => exact False.elim (packet3m (L.packet (a:=2) (b:=4) (c:=6) (d:=8) (by decide) (by decide) (by decide)) t17 alt t10)
  have t23 : v 3 4 6 = false := by
    cases alt : v 3 4 6 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=6) (e:=8) ⟨3,4,(by decide),(by decide),(by decide),(by decide),s1,alt,t11⟩)
  have t24 : v 6 8 13 = false := by
    cases alt : v 6 8 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=8) (e:=13) ⟨4,6,(by decide),(by decide),(by decide),(by decide),t17,t11,alt⟩)
  have t25 : v 7 10 12 = false := by
    cases alt : v 7 10 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=6) (d:=12) (e:=13) ⟨7,10,(by decide),(by decide),(by decide),(by decide),t18,alt,t12⟩)
  have t26 : v 6 11 13 = true := by
    cases alt : v 6 11 13 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=13) (f:=14) ⟨4,6,11,(by decide),(by decide),(by decide),(by decide),(by decide),t23,t16,alt,t13⟩)
  have t27 : v 9 10 12 = true := by
    cases alt : v 9 10 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=7) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t19 ⟨8,9,(by decide),(by decide),(by decide),(by decide),L.central.2.2.2,s5,alt⟩)
  have t28 : v 8 9 13 = true := by
    cases alt : v 8 9 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=7) (c:=12) (d:=9) (z:=13) ⟨11,(by decide),(by decide),(by decide),t19,s8⟩ ⟨8,(by decide),(by decide),(by decide),L.central.2.2.2,alt⟩)
  have t29 : v 4 8 9 = false := by
    cases alt : v 4 8 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=13) ⟨4,8,(by decide),(by decide),(by decide),(by decide),t22,alt,t28⟩)
  have t30 : v 0 3 4 = true := by
    cases alt : v 0 3 4 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=7) (f:=11) ⟨3,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t23,t3,t9⟩)
  have t31 : v 1 3 4 = true := by
    cases alt : v 1 3 4 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=1) (e:=7) (f:=11) ⟨3,4,6,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t23,t3,t9⟩)
  have t32 : v 4 6 9 = true := by
    cases alt : v 4 6 9 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨4,6,9,(by decide),(by decide),(by decide),(by decide),(by decide),t23,alt,t7,s6⟩)
  have t33 : v 6 12 13 = true := by
    cases alt : v 6 12 13 with
    | true => rfl
    | false => exact False.elim (packet0m (L.packet (a:=6) (b:=11) (c:=12) (d:=13) (by decide) (by decide) (by decide)) t26 alt s8)
  have t34 : v 5 9 10 = false := by
    cases alt : v 5 9 10 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=12) (e:=13) ⟨9,10,(by decide),(by decide),(by decide),(by decide),alt,t27,t12⟩)
  have t35 : v 5 9 13 = true := by
    cases alt : v 5 9 13 with
    | true => rfl
    | false => exact False.elim (packet1m (L.packet (a:=5) (b:=8) (c:=9) (d:=13) (by decide) (by decide) (by decide)) t8 alt t28)
  have t36 : v 5 8 13 = true := by
    cases alt : v 5 8 13 with
    | true => rfl
    | false => exact False.elim (packet2m (L.packet (a:=5) (b:=8) (c:=9) (d:=13) (by decide) (by decide) (by decide)) t8 alt t28)
  have t37 : v 6 7 13 = true := by
    cases alt : v 6 7 13 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=5) (c:=9) (d:=7) (z:=13) ⟨8,(by decide),(by decide),(by decide),t8,t28⟩ ⟨6,(by decide),(by decide),(by decide),s4,alt⟩)
  have t38 : v 1 5 8 = false := by
    cases alt : v 1 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=1) (d:=9) (e:=13) ⟨5,8,(by decide),(by decide),(by decide),(by decide),alt,t8,t28⟩)
  have t39 : v 2 5 8 = false := by
    cases alt : v 2 5 8 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=13) ⟨5,8,(by decide),(by decide),(by decide),(by decide),alt,t8,t28⟩)
  have t40 : v 9 13 14 = false := by
    cases alt : v 9 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=13) (e:=14) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t8,t28,alt⟩)
  have t41 : v 9 13 15 = false := by
    cases alt : v 9 13 15 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=13) (e:=15) ⟨8,9,(by decide),(by decide),(by decide),(by decide),t8,t28,alt⟩)
  have t42 : v 3 4 8 = true := by
    cases alt : v 3 4 8 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=3) (e:=10) (f:=11) ⟨4,8,9,(by decide),(by decide),(by decide),(by decide),(by decide),alt,t29,s5,s6⟩)
  have t43 : v 0 1 5 = true := by
    cases alt : v 0 1 5 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=0) (c:=4) (d:=5) (z:=8) ⟨3,(by decide),(by decide),(by decide),t30,t42⟩ ⟨1,(by decide),(by decide),(by decide),alt,t38⟩)
  have t44 : v 0 2 5 = true := by
    cases alt : v 0 2 5 with
    | true => rfl
    | false => exact False.elim (L.apart44 (a:=0) (c:=4) (d:=5) (z:=8) ⟨3,(by decide),(by decide),(by decide),t30,t42⟩ ⟨2,(by decide),(by decide),(by decide),alt,t39⟩)
  have t45 : v 0 1 3 = false := by
    cases alt : v 0 1 3 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=4) (e:=5) ⟨1,3,(by decide),(by decide),(by decide),(by decide),alt,t31,s2⟩)
  have t46 : v 6 9 13 = false := by
    cases alt : v 6 9 13 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=9) (e:=13) ⟨4,6,(by decide),(by decide),(by decide),(by decide),t17,t32,alt⟩)
  have t47 : v 4 6 12 = false := by
    cases alt : v 4 6 12 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=2) (d:=12) (e:=13) ⟨4,6,(by decide),(by decide),(by decide),(by decide),t17,alt,t33⟩)
  have t48 : v 1 5 9 = false := by
    cases alt : v 1 5 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=9) (e:=13) ⟨1,5,(by decide),(by decide),(by decide),(by decide),t43,alt,t35⟩)
  have t49 : v 2 5 9 = false := by
    cases alt : v 2 5 9 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=0) (d:=9) (e:=13) ⟨2,5,(by decide),(by decide),(by decide),(by decide),t44,alt,t35⟩)
  have t50 : v 8 13 14 = false := by
    cases alt : v 8 13 14 with
    | false => rfl
    | true => exact False.elim (L.noPos (a:=5) (d:=14) (e:=15) ⟨8,13,(by decide),(by decide),(by decide),(by decide),t36,alt,s9⟩)
  have t51 : v 7 9 13 = false := by
    cases alt : v 7 9 13 with
    | false => rfl
    | true => exact False.elim (packet0m (L.packet (a:=6) (b:=7) (c:=9) (d:=13) (by decide) (by decide) (by decide)) t37 t46 alt)
  have t52 : v 11 12 14 = false := by
    cases alt : v 11 12 14 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=7) (c:=12) (d:=13) (z:=14) ⟨11,(by decide),(by decide),(by decide),t19,alt⟩ ⟨9,(by decide),(by decide),(by decide),t51,t40⟩)
  have t53 : v 11 14 15 = false := by
    cases alt : v 11 14 15 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=7) (c:=14) (d:=13) (z:=15) ⟨11,(by decide),(by decide),(by decide),t20,alt⟩ ⟨9,(by decide),(by decide),(by decide),t51,t41⟩)
  have t54 : v 1 3 11 = false := by
    cases alt : v 1 3 11 with
    | false => rfl
    | true => exact False.elim (L.apart35 (a:=1) (b:=3) (d:=10) (z:=11) (by decide) (by decide) alt ⟨5,9,(by decide),(by decide),(by decide),(by decide),t48,t34,s6⟩)
  have t55 : v 4 6 10 = false := by
    cases alt : v 4 6 10 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=2) (c:=6) (d:=9) (z:=10) ⟨4,(by decide),(by decide),(by decide),t17,alt⟩ ⟨5,(by decide),(by decide),(by decide),t49,t34⟩)
  have t56 : v 3 11 12 = true := by
    cases alt : v 3 11 12 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=12) (f:=14) ⟨1,3,11,(by decide),(by decide),(by decide),(by decide),(by decide),t45,t54,alt,t52⟩)
  have t57 : v 3 11 14 = true := by
    cases alt : v 3 11 14 with
    | true => rfl
    | false => exact False.elim (L.noNeg (a:=0) (e:=14) (f:=15) ⟨1,3,11,(by decide),(by decide),(by decide),(by decide),(by decide),t45,t54,alt,t53⟩)
  have t58 : v 6 10 12 = true := by
    cases alt : v 6 10 12 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=11) (d:=10) (z:=12) (by decide) (by decide) t56 ⟨4,6,(by decide),(by decide),(by decide),(by decide),t23,t55,alt⟩)
  have t59 : v 6 12 14 = true := by
    cases alt : v 6 12 14 with
    | true => rfl
    | false => exact False.elim (L.apart35 (a:=3) (b:=11) (d:=12) (z:=14) (by decide) (by decide) t57 ⟨4,6,(by decide),(by decide),(by decide),(by decide),t23,t47,alt⟩)
  have t60 : v 10 12 14 = false := by
    cases alt : v 10 12 14 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=6) (c:=12) (d:=13) (z:=14) ⟨10,(by decide),(by decide),(by decide),t58,alt⟩ ⟨8,(by decide),(by decide),(by decide),t24,t50⟩)
  have t61 : v 12 14 15 = false := by
    cases alt : v 12 14 15 with
    | false => rfl
    | true => exact False.elim (L.apart44 (a:=6) (c:=14) (d:=13) (z:=15) ⟨12,(by decide),(by decide),(by decide),t59,alt⟩ ⟨9,(by decide),(by decide),(by decide),t46,t41⟩)
  exact L.apart35 (a:=7) (b:=11) (d:=14) (z:=15) (by decide) (by decide) t21 ⟨10,12,(by decide),(by decide),(by decide),(by decide),t25,t60,t61⟩

private theorem case758 : WordExcluded 11341 := by
  intro v L fits
  exact obstruction30 L (fits 0) (fits 2) (fits 3) (fits 4) (fits 5) (fits 8) (fits 9) (fits 10) (fits 11) (fits 13)

def verifiedIndices : List Nat := [0,1,2,3,4,6,7,8,15,16,17,18,50,62,78,180,181,182,183,186,187,188,189,195,196,197,198,200,204,259,260,261,262,263,264,265,266,267,268,269,330,331,332,333,345,346,347,348,465,560,570,571,572,573,585,586,587,588,750,751,752,753,756,757,758,759,765,766,767,768,774,829,830,831,832,833,834,835,836,837,838,839,855,900,901,902,903,906,907,908,909,911,912,915,916,917,918,919,920,924,975]
def verifiedWords : List Nat := [1092,1093,1094,1096,1097,1099,1100,1101,1112,1113,1114,1115,1379,1606,1627,3140,3141,3142,3144,3147,3148,3149,3153,3160,3161,3162,3163,3171,3176,4450,4451,4452,4453,4454,4456,4457,4458,4459,4460,4461,5188,5189,5190,5192,5208,5209,5210,5211,6744,9059,9284,9285,9286,9288,9304,9305,9306,9307,11332,11333,11334,11336,11339,11340,11341,11345,11352,11353,11354,11355,11368,12642,12643,12644,12645,12646,12648,12649,12650,12651,12652,12653,12888,13380,13381,13382,13384,13387,13388,13389,13393,13395,13396,13400,13401,13402,13403,13410,13411,13416,13912]

private def AllExcluded : List Nat → Prop
  | [] => True
  | w :: rest => WordExcluded w ∧ AllExcluded rest

private theorem member_excluded (ws : List Nat) (all : AllExcluded ws) {w : Nat}
    (mem : w ∈ ws) : WordExcluded w := by
  induction ws with
  | nil => simp at mem
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with eq | h
    · exact eq ▸ all.1
    · exact ih all.2 h

theorem verified_words_excluded (w : Nat) (member : w ∈ verifiedWords) : WordExcluded w :=
  member_excluded verifiedWords ⟨case0,case1,case2,case3,case4,case6,case7,case8,case15,case16,case17,case18,case50,case62,case78,case180,case181,case182,case183,case186,case187,case188,case189,case195,case196,case197,case198,case200,case204,case259,case260,case261,case262,case263,case264,case265,case266,case267,case268,case269,case330,case331,case332,case333,case345,case346,case347,case348,case465,case560,case570,case571,case572,case573,case585,case586,case587,case588,case750,case751,case752,case753,case756,case757,case758,case759,case765,case766,case767,case768,case774,case829,case830,case831,case832,case833,case834,case835,case836,case837,case838,case839,case855,case900,case901,case902,case903,case906,case907,case908,case909,case911,case912,case915,case916,case917,case918,case919,case920,case924,case975,True.intro⟩ member

end OMA.E107ReachBridge

#print axioms OMA.E107ReachBridge.verified_words_excluded
