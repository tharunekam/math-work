import NineMatchingNumerics

namespace Erdos132.NineMatchingBalance
open Erdos132.PatternRestriction Erdos132.FiveColourRejection Erdos132.NineExteriorGeometry
open Erdos132.NineMatchingSystem Erdos132.NineMatchingRows Erdos132.NineMatchingStars
open Erdos132.NinePhysicalWeights Erdos132.NineHistogram Erdos132.RedMask Erdos132.DoubleMatchingCover

def Targets {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) : Prop :=
  pairCount d (e.colour 0)=10 ∧ pairCount d (e.colour 1)=10 ∧ pairCount d (e.colour 2)=10 ∧
  pairCount d (e.colour 3)=3 ∧ pairCount d (e.colour 4)=3

private theorem last_three : ∀a b c : Fin 5,
    let p := profile [a.val,b.val,c.val]
    p.a=indicator 0 a.val+indicator 0 b.val+indicator 0 c.val ∧
    p.b=indicator 1 a.val+indicator 1 b.val+indicator 1 c.val ∧
    p.c=indicator 2 a.val+indicator 2 b.val+indicator 2 c.val ∧
    p.blue=indicator 3 a.val+indicator 3 b.val+indicator 3 c.val ∧
    p.red=indicator 4 a.val+indicator 4 b.val+indicator 4 c.val := by decide +kernel

theorem rows_and_totals {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) (count : Targets e)
    (x y z : Fin 9) (hx : Fresh e x) (hy : Fresh e y) (hz : Fresh e z)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    let o := oldCounts 6 root
    let a := radialProfile 6 (radial e x)
    let b := radialProfile 6 (radial e y)
    let c := radialProfile 6 (radial e z)
    let h := profile [(col e x y).val,(col e x z).val,(col e y z).val]
    let s := joined (joined (joined (joined o a) b) c) h
    ((joined o a).a≤10 ∧ (joined o a).b≤10 ∧ (joined o a).c≤10) ∧
    s.a=10 ∧ s.b=10 ∧ s.c=10 ∧ s.blue=3 ∧ s.red=3 := by
  obtain ⟨a,b,c,u,v⟩ := count
  obtain ⟨e0,e1,e2,e3,e4⟩ := last_three (col e x y) (col e x z) (col e y z)
  have h0 := actual_histogram e x y z hx hy hz xy xz yz 0
  have h1 := actual_histogram e x y z hx hy hz xy xz yz 1
  have h2 := actual_histogram e x y z hx hy hz xy xz yz 2
  have h3 := actual_histogram e x y z hx hy hz xy xz yz 3
  have h4 := actual_histogram e x y z hx hy hz xy xz yz 4
  simp only [oldCounts,joined,radialProfile,profile,digits,col] at *
  exact ⟨⟨by omega,by omega,by omega⟩,by omega,by omega,by omega,by omega,by omega⟩

private theorem blue_star {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) (s : System e)
    (x y z : Fin 9) (hx : Fresh e x) (hy : Fresh e y) (hz : Fresh e z) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (if position (radial e x) 3<6 then 1 else 0)+
      (if (col e x y).val=3 then 1 else 0)+(if (col e x z).val=3 then 1 else 0)≤1 := by
  rcases position_cases (radial e x) 3 with ⟨none,_⟩|⟨i,whereAt,colour⟩
  · have noBoth : ¬((col e x y).val=3 ∧ (col e x z).val=3) := by
      rintro ⟨a,b⟩
      exact yz (s.same 3 (Or.inl rfl) x y z xy xz (Fin.ext a) (Fin.ext b))
    rw [none]
    split <;> split <;> split <;> omega
  · have atOld : col e x (e.site i)=3 :=
      (col_comm e x _).trans ((red_digit e x i).symm.trans colour)
    have neither (v : Fin 9) (fresh : Fresh e v) (ne : x≠v) : (col e x v).val≠3 := by
      intro yes
      exact fresh i (s.same 3 (Or.inl rfl) x (e.site i) v (Ne.symm (hx i)) ne atOld (Fin.ext yes))
    rw [whereAt,if_pos i.isLt,if_neg (neither y hy xy),if_neg (neither z hz xz)]
    decide

theorem last_hue {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) (s : System e)
    (x y : Fin 9) (hx : Fresh e x) (hy : Fresh e y) (xy : x≠y) : (col e x y).val<4 := by
  have no := s.no_red x y hx hy xy
  by_contra! high
  exact no (Fin.ext (by have bound := (col e x y).isLt; omega))

theorem finished {root : Nat} {d : Colouring 9 5} (e : Embedding (board 6 root) d) (s : System e)
    (count : Targets e) (x y z : Fin 9) (hx : Fresh e x) (hy : Fresh e y) (hz : Fresh e z)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    finish (findRow (radial e x)) (findRow (radial e y)) (findRow (radial e z))
      (oldCounts 6 root) (col e x y).val (col e x z).val (col e y z).val=true := by
  obtain ⟨_,a,b,c,k,l⟩ := rows_and_totals e count x y z hx hy hz xy xz yz
  have xBlue := blue_star e s x y z hx hy hz xy xz yz
  have yBlue := blue_star e s y x z hy hx hz xy.symm yz xz
  have zBlue := blue_star e s z x y hz hx hy xz.symm yz.symm xy
  rw [col_comm e y x] at yBlue
  rw [col_comm e z x,col_comm e z y] at zBlue
  exact decide_eq_true ⟨a,b,c,k,l,xBlue,yBlue,zBlue⟩

end Erdos132.NineMatchingBalance
#print axioms Erdos132.NineMatchingBalance.rows_and_totals
#print axioms Erdos132.NineMatchingBalance.last_hue
#print axioms Erdos132.NineMatchingBalance.finished
