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

theorem positiveThenNegative {v : Table} (L : Laws v)
    {a b c d e f g h : Point} (ab : a < b) (bc : b < c) (cd : c < d)
    (de : d < e) (ef : e < f) (fg : f < g) (gh : g < h)
    (u : v a b c = true) (w : v b c d = true)
    (x : v d e f = false) (y : v e f g = false) (z : v f g h = false) : False := by
  cases p : v c d e with
  | true => exact L.noPos ⟨b,c,ab,bc,cd,de,u,w,p⟩
  | false => exact L.noNeg ⟨d,e,f,cd,de,ef,fg,gh,p,x,y,z⟩

theorem negativeThenPositive {v : Table} (L : Laws v)
    {a b c d e f g h : Point} (ab : a < b) (bc : b < c) (cd : c < d)
    (de : d < e) (ef : e < f) (fg : f < g) (gh : g < h)
    (u : v a b c = false) (w : v b c d = false) (x : v c d e = false)
    (y : v e f g = true) (z : v f g h = true) : False := by
  cases p : v d e f with
  | false => exact L.noNeg ⟨b,c,d,ab,bc,cd,de,ef,u,w,x,p⟩
  | true => exact L.noPos ⟨e,f,de,ef,fg,gh,p,y,z⟩

theorem case266 {v : Table} (L : Laws v)
    (s5 : v 5 6 7 = true) (s9 : v 9 10 11 = false)
    (s10 : v 10 11 12 = false) (s11 : v 11 12 13 = false) : False :=
  positiveThenNegative L (a:=5) (b:=6) (c:=7) (d:=9) (e:=10) (f:=11) (g:=12) (h:=13)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s5 L.central.2.1 s9 s10 s11

end OMA.E107ReachBridge

#print axioms OMA.E107ReachBridge.positiveThenNegative
#print axioms OMA.E107ReachBridge.negativeThenPositive
#print axioms OMA.E107ReachBridge.case266
