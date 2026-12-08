import DirectSixReadout
import PhysicalSixNormalization

namespace Erdos132.DirectSixNormalization

open Finset
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.PackedSubword (Realizes)
open Erdos132.ReflectedPattern (colour digit)

/-- A root word drawn on exactly the named physical set. The four palette
slots always span the same values, even if some slots are unused locally. -/
structure Drawing (n : Nat) (S : Finset Plane) (value : Fin 4 → ℝ) (word : Nat) where
  site : Fin n ↪ Plane
  enumerates : ∀x,x∈S ↔ ∃i,site i=x
  colors : Equiv.Perm (Fin 4)
  measured : ∀i j,i≠j → sqDist (site i) (site j)=value (colors (colour (k:=4) word i j))

private theorem swap {n k : Nat} [NeZero k] (w : Nat) (i j : Fin n) :
    colour (k:=k) w i j=colour (k:=k) w j i := by
  simp only [colour,digit,min_comm i.val j.val,max_comm i.val j.val]

private theorem reverse_dist (x y : Plane) : sqDist x y=sqDist y x :=
  congrArg (fun d : ℝ=>d^2) (dist_comm x y)

theorem physical_result {c : Catalogue} {n old raw : Nat} (normalize : Normal c n old)
    (under : raw<rawCount n) {S : Finset Plane} (p : Fin n ↪ Plane)
    (full : ∀x,x∈S ↔ ∃i,p i=x) (value : Fin 4 → ℝ) (uniq : Function.Injective value)
    (nonzero : ∀u,value u≠0) (colors : Equiv.Perm (Fin 4))
    (edges : ∀i j : Fin n,i<j → sqDist (p i) (p j)=
      value (colors (colour (k:=4) (input n old raw) i j))) :
    ∃z<c.positiveCount,Nonempty (Drawing n S value (c.positiveWord z)) := by
  have actual : Realizes n 4 (input n old raw) :=
    ⟨p,value ∘ colors,uniq.comp colors.injective,fun u=>nonzero (colors u),edges⟩
  obtain ⟨z,hz,s,h,relabel⟩:=normalize raw under actual
  have any (i j : Fin n) (ne : i≠j) : sqDist (p i) (p j)=
      value (colors (colour (k:=4) (input n old raw) i j)) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact edges _ _ lt
    · rw [reverse_dist,swap (input n old raw) i j]
      exact edges _ _ gt
  refine ⟨z,hz,⟨⟨s.toEmbedding.trans p,?_,h.trans colors,?_⟩⟩⟩
  · intro x
    constructor
    · intro mem
      obtain ⟨i,eq⟩:=(full x).mp mem
      exact ⟨s.symm i,by change p (s (s.symm i))=x;rw [s.apply_symm_apply,eq]⟩
    · rintro ⟨j,eq⟩
      exact (full x).mpr ⟨s j,eq⟩
  · intro i j ne
    change sqDist (p (s i)) (p (s j))=value (colors (h _))
    rw [any _ _ (s.injective.ne ne),relabel i j ne]

theorem four_points {c : Catalogue} (norm : Normal c 4 0)
    {S : Finset Plane} (p : Fin 4 ↪ Plane) (full : ∀x,x∈S ↔ ∃i,p i=x)
    (value : Fin 4 → ℝ) (unique : Function.Injective value) (nonzero : ∀u,value u≠0)
    (f : Fin 4 → Fin 4 → Fin 4) (measured : ∀i j,i<j → sqDist (p i) (p j)=value (f i j)) :
    ∃z<c.positiveCount,Nonempty (Drawing 4 S value (c.positiveWord z)) := by
  have size := radix4_small (four_bounds f)
  rw [four_length] at size
  apply physical_result (raw:=radix4 (fourLabels f)) norm size p full value unique nonzero (Equiv.refl _)
  intro i j lt
  have eq : colour (k:=4) (input 4 0 (radix4 (fourLabels f))) i j=f i j := by
    apply Fin.ext
    change digit 4 _ i j%4=_
    rw [four_input f i j lt,Nat.mod_eq_of_lt (f i j).isLt]
  rw [eq]
  exact measured _ _ lt

private def extend {n : Nat} (p : Fin n ↪ Plane) (x : Plane) (apart : ∀i,p i≠x) :
    Fin (n+1) ↪ Plane where
  toFun j:=if h : j.val<n then p ⟨j.val,h⟩ else x
  inj' := by
    intro i j eq
    by_cases hi : i.val<n
    · by_cases hj : j.val<n
      · simp only [dif_pos hi,dif_pos hj] at eq
        exact Fin.ext (congrArg Fin.val (p.injective eq))
      · simp only [dif_pos hi,dif_neg hj] at eq
        exact False.elim (apart _ eq)
    · by_cases hj : j.val<n
      · simp only [dif_neg hi,dif_pos hj] at eq
        exact False.elim (apart _ eq.symm)
      · apply Fin.ext
        omega

theorem add_point {c : Catalogue} {n old : Nat} (stage : n=4 ∨ n=5)
    (norm : Normal c (n+1) old) {S : Finset Plane} {value : Fin 4 → ℝ}
    (draw : Drawing n S value old) (unique : Function.Injective value) (nonzero : ∀u,value u≠0)
    (x : Plane) (outside : x∉S) (newLabels : Fin n → Fin 4)
    (distances : ∀i,sqDist (draw.site i) x=value (newLabels i)) :
    ∃z<c.positiveCount,Nonempty (Drawing (n+1) (insert x S) value (c.positiveWord z)) := by
  classical
  let f:=fun i=>draw.colors.symm (newLabels i)
  have apart (i : Fin n) : draw.site i≠x := fun eq=>outside ((draw.enumerates x).mpr ⟨i,eq⟩)
  let p:=extend draw.site x apart
  have full (t : Plane) : t∈insert x S ↔ ∃i,p i=t := by
    constructor
    · intro member
      rcases mem_insert.mp member with eq|orig
      · exact ⟨Fin.last n,by change (if h : n<n then draw.site ⟨n,h⟩ else x)=t
                            rw [dif_neg (lt_irrefl _),eq]⟩
      · obtain ⟨i,eq⟩:=(draw.enumerates t).mp orig
        exact ⟨i.castSucc,by change (if h : i.val<n then draw.site ⟨i.val,h⟩ else x)=t
                            rw [dif_pos i.isLt];exact eq⟩
    · rintro ⟨i,rfl⟩
      by_cases h : i.val<n
      · change (if h : i.val<n then draw.site ⟨i.val,h⟩ else x)∈insert x S
        rw [dif_pos h]
        exact mem_insert_of_mem ((draw.enumerates _).mpr ⟨⟨i.val,h⟩,rfl⟩)
      · change (if h : i.val<n then draw.site ⟨i.val,h⟩ else x)∈insert x S
        rw [dif_neg h]
        exact mem_insert_self _ _
  have current : n+1=5 ∨ n+1=6 := by omega
  have count : rawCount (n+1)=4^n := by rcases stage with rfl|rfl <;> decide
  apply physical_result norm (count.symm ▸ star_small f) p full value unique nonzero draw.colors
  intro i j lt
  have forward : i.val<j.val := lt
  have first : i.val<n := by omega
  let a : Fin n:=⟨i.val,first⟩
  have pin : p i=draw.site a := dif_pos first
  rw [pin]
  by_cases hj : j.val<n
  · let b : Fin n:=⟨j.val,hj⟩
    have inside : p j=draw.site b := dif_pos hj
    have notLast : j.val+1≠n+1 := by omega
    have read : colour (k:=4) (input (n+1) old (star f)) i j=colour (k:=4) old a b := by
      apply Fin.ext
      change digit (n+1) _ _ _%4=digit n old _ _%4
      rw [extension_input current old (star f) i j lt,if_neg notLast,Nat.add_sub_cancel]
    rw [inside,read]
    exact draw.measured _ _ (fun same=>Nat.ne_of_lt forward (congrArg Fin.val same))
  · have last : j.val+1=n+1 := by omega
    have outsideJ : p j=x := dif_neg hj
    have read : colour (k:=4) (input (n+1) old (star f)) i j=f a := by
      apply Fin.ext
      change digit (n+1) _ _ _%4=_
      rw [extension_input current old (star f) i j lt,if_pos last]
      change (star f/4^a.val%4)%4=_
      rw [star_at,Nat.mod_eq_of_lt (f a).isLt]
    rw [outsideJ,read]
    simpa only [f,Equiv.apply_symm_apply] using distances a

end Erdos132.DirectSixNormalization
#print axioms Erdos132.DirectSixNormalization.physical_result
#print axioms Erdos132.DirectSixNormalization.four_points
#print axioms Erdos132.DirectSixNormalization.add_point
