import MixedGeometry

/-! Transfer from the registered sixteen-point mixed central quartet cases. -/
namespace E107.Mixed
open OMA.E107ReachBridge

def Packet (g : Table) : Prop := ∀ a b c d : Point, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

def NoMono5 (g : Table) : Prop := ∀ a b c d e : Point,
  a < b → b < c → c < d → d < e → ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)

def NoMono6 (g : Table) : Prop := ∀ a b c d e f : Point,
  a < b → b < c → c < d → d < e → e < f →
  ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)

def NoJoined44 (g : Table) : Prop := ∀ a b c d e f : Point,
  a < c → c < d → d < b → a < e → e < f → f < b →
  ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)

def NoJoined53 (g : Table) : Prop := ∀ a b x d e f : Point,
  a < x → x < b → a < d → d < e → e < f → f < b →
  ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)



theorem packet {h : Table} (L : Laws h) : Packet h := fun _ _ _ _ => L.packet

theorem noMono5 {h : Table} (L : Laws h) : NoMono5 h := by
  intro a b c d e ab bc cd de signs
  exact L.noPos ⟨b,c,ab,bc,cd,de,signs⟩

theorem noMono6 {h : Table} (L : Laws h) : NoMono6 h := by
  intro a b c d e f ab bc cd de ef signs
  exact L.noNeg ⟨b,c,d,ab,bc,cd,de,ef,signs⟩

theorem noJoined44 {h : Table} (L : Laws h) : NoJoined44 h := by
  intro a b c d e f ac cd db ae ef fb signs
  obtain ⟨s,t,u,v⟩ := signs
  exact L.apart44 ⟨c,ac,cd,db,s,t⟩ ⟨e,ae,ef,fb,u,v⟩

theorem noJoined53 {h : Table} (L : Laws h) : NoJoined53 h := by
  intro a b x d e f ax xb ad de ef fb signs
  obtain ⟨s,t,u,v⟩ := signs
  exact L.apart35 ax xb s ⟨d,e,ad,de,ef,fb,t,u,v⟩

inductive Region where
  | h1_r1_h1
  | h1_r1_h2
  | h1_r1_h3
  | h1_r1_h4
  | h2_r2_h1
  | h2_r2_h2
  | h2_r2_h3
  | h2_r2_h4
  | h3_r1_h1
  | h3_r1_h2
  | h3_r1_h3
  | h3_r1_h4
  | h4_r1_h1
  | h4_r1_h2
  | h4_r1_h3
  | h4_r1_h4

def Region.holds : Region → Table → Prop
  | .h1_r1_h1, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = false ∧ h 9 10 11 = false ∧ h 5 6 8 = false
  | .h1_r1_h2, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = false ∧ h 9 10 11 = false ∧ h 5 6 8 = true ∧ h 8 10 11 = true
  | .h1_r1_h3, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = false ∧ h 9 10 11 = false ∧ h 5 6 8 = true ∧ h 8 10 11 = false ∧ h 2 3 4 = true
  | .h1_r1_h4, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = false ∧ h 9 10 11 = false ∧ h 5 6 8 = true ∧ h 8 10 11 = false ∧ h 2 3 4 = false
  | .h2_r2_h1, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = false ∧ h 9 10 11 = true ∧ h 5 6 7 = false ∧ h 7 10 11 = false
  | .h2_r2_h2, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = false ∧ h 9 10 11 = true ∧ h 5 6 7 = false ∧ h 7 10 11 = true
  | .h2_r2_h3, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = false ∧ h 9 10 11 = true ∧ h 5 6 7 = true ∧ h 7 10 11 = false
  | .h2_r2_h4, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = false ∧ h 9 10 11 = true ∧ h 5 6 7 = true ∧ h 7 10 11 = true
  | .h3_r1_h1, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = true ∧ h 9 10 11 = false ∧ h 11 12 13 = true ∧ h 2 3 4 = true
  | .h3_r1_h2, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = true ∧ h 9 10 11 = false ∧ h 11 12 13 = true ∧ h 2 3 4 = false
  | .h3_r1_h3, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = true ∧ h 9 10 11 = false ∧ h 11 12 13 = false ∧ h 2 3 4 = true
  | .h3_r1_h4, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = true ∧ h 9 10 11 = false ∧ h 11 12 13 = false ∧ h 2 3 4 = false
  | .h4_r1_h1, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = true ∧ h 9 10 11 = true ∧ h 8 9 10 = true ∧ h 2 3 4 = true
  | .h4_r1_h2, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = true ∧ h 9 10 11 = true ∧ h 8 9 10 = true ∧ h 2 3 4 = false
  | .h4_r1_h3, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = true ∧ h 9 10 11 = true ∧ h 8 9 10 = false ∧ h 2 3 4 = true
  | .h4_r1_h4, h => h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false ∧ h 4 5 6 = true ∧ h 9 10 11 = true ∧ h 8 9 10 = false ∧ h 2 3 4 = false

def Closes (r : Region) : Prop := ∀ h, Laws h → r.holds h → False

theorem covered {h : Table} (L : Laws h) : ∃ r : Region, r.holds h := by
  obtain ⟨c0,c1,c2,c3⟩ := L.central
  cases s1 : h 4 5 6 with
  | false =>
    cases s2 : h 9 10 11 with
    | false =>
      cases s3 : h 5 6 8 with
      | false =>
        exact ⟨.h1_r1_h1, c0,c1,c2,c3,s1,s2,s3⟩
      | true =>
        cases s4 : h 8 10 11 with
        | false =>
          cases s5 : h 2 3 4 with
          | false =>
            exact ⟨.h1_r1_h4, c0,c1,c2,c3,s1,s2,s3,s4,s5⟩
          | true =>
            exact ⟨.h1_r1_h3, c0,c1,c2,c3,s1,s2,s3,s4,s5⟩
        | true =>
          exact ⟨.h1_r1_h2, c0,c1,c2,c3,s1,s2,s3,s4⟩
    | true =>
      cases s3 : h 5 6 7 with
      | false =>
        cases s4 : h 7 10 11 with
        | false =>
          exact ⟨.h2_r2_h1, c0,c1,c2,c3,s1,s2,s3,s4⟩
        | true =>
          exact ⟨.h2_r2_h2, c0,c1,c2,c3,s1,s2,s3,s4⟩
      | true =>
        cases s4 : h 7 10 11 with
        | false =>
          exact ⟨.h2_r2_h3, c0,c1,c2,c3,s1,s2,s3,s4⟩
        | true =>
          exact ⟨.h2_r2_h4, c0,c1,c2,c3,s1,s2,s3,s4⟩
  | true =>
    cases s2 : h 9 10 11 with
    | false =>
      cases s3 : h 11 12 13 with
      | false =>
        cases s4 : h 2 3 4 with
        | false =>
          exact ⟨.h3_r1_h4, c0,c1,c2,c3,s1,s2,s3,s4⟩
        | true =>
          exact ⟨.h3_r1_h3, c0,c1,c2,c3,s1,s2,s3,s4⟩
      | true =>
        cases s4 : h 2 3 4 with
        | false =>
          exact ⟨.h3_r1_h2, c0,c1,c2,c3,s1,s2,s3,s4⟩
        | true =>
          exact ⟨.h3_r1_h1, c0,c1,c2,c3,s1,s2,s3,s4⟩
    | true =>
      cases s3 : h 8 9 10 with
      | false =>
        cases s4 : h 2 3 4 with
        | false =>
          exact ⟨.h4_r1_h4, c0,c1,c2,c3,s1,s2,s3,s4⟩
        | true =>
          exact ⟨.h4_r1_h3, c0,c1,c2,c3,s1,s2,s3,s4⟩
      | true =>
        cases s4 : h 2 3 4 with
        | false =>
          exact ⟨.h4_r1_h2, c0,c1,c2,c3,s1,s2,s3,s4⟩
        | true =>
          exact ⟨.h4_r1_h1, c0,c1,c2,c3,s1,s2,s3,s4⟩

theorem impossible_of_regions (all : ∀ r, Closes r) (h : Table) (L : Laws h) : False := by
  obtain ⟨r, hr⟩ := covered L
  exact all r h L hr

end E107.Mixed
