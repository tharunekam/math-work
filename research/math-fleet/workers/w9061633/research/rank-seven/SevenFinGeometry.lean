import SevenComplete
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

namespace E19Seven.FinGeometry

abbrev Point := Fin 13
abbrev Block := Finset Point

def pt (n : Nat) : Point := ⟨n%13,Nat.mod_lt _ (by decide)⟩
def six (n : Nat) : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩

@[simp] theorem pt_val (v : Point) : pt v.val=v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
@[simp] theorem six_val (i : Fin 6) : six i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def first (lines : Fin 6 → Block) (i p : Nat) : Bool := decide (pt p∈lines (six i))
def seventh (line : Block) (p : Nat) : Bool := decide (pt p∈line)

theorem count_line (b : Block) :
    (List.range 13).countP (fun p => decide (pt p∈b))=b.card := by
  classical
  have all : (List.finRange 13).toFinset=(Finset.univ : Finset Point) := by ext v; simp
  have nd : (List.finRange 13).Nodup := by decide +kernel
  have eq := nd.card_eq_countP (P:=fun v=>v∈b)
  rw [all] at eq
  have filt : (Finset.univ.filter (fun v : Point=>v∈b))=b := by ext v; simp
  rw [filt] at eq
  have range : (List.finRange 13).map Fin.val=List.range 13 := by decide +kernel
  rw [←range,List.countP_map]
  simpa [Function.comp_def] using eq.symm

private theorem asNat_eq {x y : Nat} (hx : x∈List.range 13) (hy : y∈List.range 13)
    (same : pt x=pt y) : x=y := by
  have a:=congrArg Fin.val same
  simpa [pt,Nat.mod_eq_of_lt (List.mem_range.mp hx),Nat.mod_eq_of_lt (List.mem_range.mp hy)] using a

private theorem point_unique (A B : Block) {x y : Point} (cap : (A∩B).card≤1)
    (ax : x∈A) (bx : x∈B) (ay : y∈A) (by' : y∈B) : x=y :=
  Finset.card_le_one.mp cap x (Finset.mem_inter.mpr ⟨ax,bx⟩) y (Finset.mem_inter.mpr ⟨ay,by'⟩)

theorem finite_seven_visited (rows : Fin 6 → Block) (last : Block)
    (clique : ∀ i j : Fin 6,i≠j → (rows i ∩ rows j).Nonempty)
    (linear : ∀ i j : Fin 6,i≠j → (rows i ∩ rows j).card≤1)
    (cross : ∀ i : Fin 6,(rows i ∩ last).card≤1)
    (full : ∀ p : Point,p∈last ∨ ∃ i : Fin 6,p∈rows i)
    (sizes : ∀ i : Fin 6,3≤(rows i).card ∧ (rows i).card≤5)
    (lastSize : 3≤last.card ∧ last.card≤5)
    (budget : ((List.range 6).map (fun i=>cost (rows (six i)).card)).sum+
       cost last.card≤23) :
    ∃ cols∈sevenColumns,cols.Perm ((List.range 13).map (addSeventh (signature (first rows)) (seventh last))) := by
  classical
  have diff {i j : Nat} (lt : i<j) (hi : j<6) : six i≠six j := by
    intro same
    have e := congrArg Fin.val same
    simp [six,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (Nat.lt_trans lt hi)] at e
    omega
  have counts (i : Nat) : (List.range 13).countP (first rows i)=(rows (six i)).card := count_line _
  apply registered_geometry_visited (List.range 13) (first rows) (seventh last)
    List.nodup_range (by simp)
  · intro i j lt hi
    obtain ⟨v,hv⟩:=clique _ _ (diff lt hi)
    obtain ⟨a,b⟩:=Finset.mem_inter.mp hv
    exact ⟨v.val,List.mem_range.mpr v.isLt,by simpa [first] using a,by simpa [first] using b⟩
  · intro i j lt hi x hx y hy xi xj yi yj
    exact asNat_eq hx hy (point_unique _ _ (linear _ _ (diff lt hi)) (of_decide_eq_true xi)
      (of_decide_eq_true xj) (of_decide_eq_true yi) (of_decide_eq_true yj))
  · intro i x hx y hy ox oy ix iy
    have cap := cross (six i.val)
    exact asNat_eq hx hy (point_unique _ _ cap (of_decide_eq_true ix) (of_decide_eq_true ox)
       (of_decide_eq_true iy) (of_decide_eq_true oy))
  · intro p _ zero
    obtain hl|⟨i,hb⟩:=full (pt p)
    · exact decide_eq_true hl
    · have b:=signature_bit (first rows) p i.val i.isLt
      rw [zero] at b
      simp [first,hb] at b
  · intro i
    simpa [counts] using sizes i
  · simpa [seventh,count_line] using lastSize
  · simpa [earlierSizes,List.map_map,Function.comp_def,counts,seventh,count_line] using budget

end E19Seven.FinGeometry
#print axioms E19Seven.FinGeometry.finite_seven_visited
