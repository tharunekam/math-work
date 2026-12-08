import SixMeasuredSites
import SevenNormalizationPhysical

namespace Erdos132.SevenNormalization

open Finset
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (digit colour)
open Erdos132.SixPinReadout (edgeList position read_edge)
open Erdos132.DirectSixNormalization (Catalogue Normal Drawing input rawCount physical_result star star_at star_small)

theorem seven_slots : ∀i j : Fin 7,i<j →
    (edgeList (List.range 7))[position 7 i j]?=some (i.val,j.val) := by decide

theorem nine_slots : ∀i j : Fin 9,i<j →
    (edgeList (List.range 9))[position 9 i j]?=some (i.val,j.val) := by decide

theorem extension_seven {n : Nat} (size : n=7) (old raw : Nat)
    (i j : Fin n) (lt : i<j) : digit n (input n old raw) i j=
      if j.val+1=n then raw/4^i.val%4 else digit (n-1) old i j := by
  subst n
  let f:=fun x y : Nat=>if y+1=7 then raw/4^x%4 else digit 6 old x y
  have word : input 7 old raw=Erdos132.SixPinReadout.packed ((edgeList (List.range 7)).map (fun p=>f p.1 p.2)) := by
    simp only [input,show ¬7=4 by decide,if_false,Erdos132.SixPinReadout.packed,edgeList,List.map_flatMap,List.map_map,Function.comp_def,f]
  rw [word]
  apply read_edge f ?_ (seven_slots i j lt)
  intro p _
  dsimp only [f]
  split
  · exact (Nat.mod_lt _ (by decide : 0<4)).trans (by decide)
  · exact Nat.mod_lt _ (by decide)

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

theorem add_seventh {c : Catalogue} {n old : Nat} (stage : n=6)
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
  have current : n+1=7 := by omega
  have count : rawCount (n+1)=4^n := by rw [stage];decide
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
      rw [extension_seven current old (star f) i j lt,if_neg notLast,Nat.add_sub_cancel]
    rw [inside,read]
    exact draw.measured _ _ (fun same=>Nat.ne_of_lt forward (congrArg Fin.val same))
  · have last : j.val+1=n+1 := by omega
    have outsideJ : p j=x := dif_neg hj
    have read : colour (k:=4) (input (n+1) old (star f)) i j=f a := by
      apply Fin.ext
      change digit (n+1) _ _ _%4=_
      rw [extension_seven current old (star f) i j lt,if_pos last]
      change (star f/4^a.val%4)%4=_
      rw [star_at,Nat.mod_eq_of_lt (f a).isLt]
    rw [outsideJ,read]
    simpa only [f,Equiv.apply_symm_apply] using distances a

theorem seven_points (c4 c5 c6 c7 : Catalogue) (four : Normal c4 4 0)
    (five : ∀i<c4.positiveCount,Normal c5 5 (c4.positiveWord i))
    (six : ∀i<c5.positiveCount,Normal c6 6 (c5.positiveWord i))
    (seven : ∀i<c6.positiveCount,Normal c7 7 (c6.positiveWord i))
    (B : Finset Plane) (size : B.card=7) (value : Fin 4 → ℝ)
    (unique : Function.Injective value) (nonzero : ∀c,value c≠0)
    (levels : ∀x∈B,∀y∈B,x≠y → ∃c,sqDist x y=value c) :
    ∃i<c7.positiveCount,Nonempty (Drawing 7 B value (c7.positiveWord i)) := by
  classical
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<B.card by omega)
  let S:=B.erase x
  have sub : S⊆B := erase_subset _ _
  have sixSize : S.card=6 := by rw [show S=B.erase x from rfl,card_erase_of_mem hx,size]
  obtain ⟨i,hi,⟨d⟩⟩:=Erdos132.DirectSixNormalization.six_points c4 c5 c6 four five six S sixSize
    value unique nonzero (fun a ha b hb ne=>levels a (sub ha) b (sub hb) ne)
  have xout : x∉S := notMem_erase _ _
  have rays (j : Fin 6) : ∃k,sqDist (d.site j) x=value k := by
    have m:=(d.enumerates _).mpr ⟨j,rfl⟩
    exact levels _ (sub m) _ hx (fun eq=>xout (eq ▸ m))
  choose f ef using rays
  have result:=add_seventh rfl (seven i hi) d unique nonzero x xout f ef
  have same : insert x S=B := insert_erase hx
  simpa only [same] using result

end Erdos132.SevenNormalization
#print axioms Erdos132.SevenNormalization.seven_slots
#print axioms Erdos132.SevenNormalization.nine_slots
#print axioms Erdos132.SevenNormalization.extension_seven
#print axioms Erdos132.SevenNormalization.add_seventh
#print axioms Erdos132.SevenNormalization.seven_points
