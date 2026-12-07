import RegularCircleWitness
import CircleCenterPairs

namespace Erdos132.OptionalCenterExtremum
open Finset RegularCircleWitness CircleCenterPairs
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical Pointwise

private theorem inserted_palette {B P : Finset Plane} {o : Plane} {r : ℝ}
    (sub : B⊆P) (circle : ∀y∈B,dist o y=r) (oldR : r∈spectrum P) :
    spectrum (insert o B)⊆spectrum P := by
  intro d hd
  obtain ⟨⟨x,y⟩,off,atD⟩ := mem_image.mp hd
  change dist x y=d at atD
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp off
  rcases mem_insert.mp hx with rfl|bx <;> rcases mem_insert.mp hy with rfl|by'
  · exact (ne rfl).elim
  · exact ((circle y by').symm.trans atD) ▸ oldR
  · exact (((circle x bx).symm.trans (dist_comm o x)).trans atD) ▸ oldR
  · exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨sub bx,sub by',ne⟩,atD⟩

/-- For n=0,1 modulo six choose a full regular 2 floor(n/2)-gon and
add its center; when n is even first delete the zeroth polygon vertex. -/
theorem exceptional_witness (n : ℕ) (many : 5≤n) (residue : n%6=0 ∨ n%6=1) (o : Plane) :
    ∃A : Finset Plane, A.card=n ∧ (∀x∈A,x=o ∨ dist o x=1) ∧
      (rareDistances A).card+1=n/2 := by
  classical
  let t := 2*(n/2)
  have ht : 0<t := by dsimp [t];omega
  have tt : t=2*(n/2) := rfl
  have six : 6∣t := by omega
  let P := model t ht o
  have cp : P.card=t := model_card t ht o
  have allHex (j : Fin 6) : hex o j∈P := hex_in_model ht six o j
  let B := if n=t then P.erase (hex o 0) else P
  have sub : B⊆P := by
    by_cases e : n=t
    · simpa only [B,if_pos e] using erase_subset (hex o 0) P
    · simp [B,e]
  have num : B.card+1=n := by
    by_cases e : n=t
    · rw [show B=P.erase (hex o 0) by simp [B,e],card_erase_of_mem (allHex 0),cp]
      omega
    · rw [show B=P by simp [B,e],cp]
      omega
  have remain (j : Fin 6) (ne : j≠0) : hex o j∈B := by
    by_cases e : n=t
    · rw [show B=P.erase (hex o 0) by simp [B,e]]
      exact mem_erase.mpr ⟨(hex_injective o).ne ne,allHex j⟩
    · rw [show B=P by simp [B,e]];exact allHex j
  have hp := remain 1 (by decide)
  have hq := remain 2 (by decide)
  have hs := remain 3 (by decide)
  have pq : hex o 1≠hex o 2 := (hex_injective o).ne (by decide)
  have qs : hex o 2≠hex o 3 := (hex_injective o).ne (by decide)
  have ps : hex o 1≠hex o 3 := (hex_injective o).ne (by decide)
  have first : dist (hex o 1) (hex o 2)=1 := sides (by decide) o
  have second : dist (hex o 2) (hex o 3)=1 := sides (by decide) o
  have circle (y : Plane) (hy : y∈B) : dist o y=1 := model_radius ht o (sub hy)
  have out : o∉B := by
    intro h
    have t0:=circle _ h
    rw [dist_self] at t0
    norm_num at t0
  let A := insert o B
  have ca : A.card=n := by dsimp [A];rw [card_insert_of_notMem out,num]
  have loc (x : Plane) (hx : x∈A) : x=o ∨ dist o x=1 :=
    (mem_insert.mp hx).imp_right (circle x)
  have frequent : n<pairMultiplicity A 1 := by
    have extra := two_at_pin hp hq hs pq qs ps first second
    have same : pairMultiplicity A 1=pairMultiplicity B 1+B.card := insert_center out circle
    omega
  have oldR : (1:ℝ)∈spectrum P :=
    mem_image.mpr ⟨(hex o 1,hex o 2),mem_offDiag.mpr ⟨sub hp,sub hq,pq⟩,first⟩
  have incl := inserted_palette sub circle oldR
  have losses : rareDistances A⊆(spectrum P).erase 1 := by
    intro d hd
    obtain ⟨realized,_,atMost⟩ := mem_filter.mp hd
    apply mem_erase.mpr
    refine ⟨?_,incl realized⟩
    intro eq
    rw [eq,ca] at atMost
    omega
  have high := card_le_card losses
  rw [card_erase_of_mem oldR] at high
  have bound : (spectrum P).card≤t/2 := spectrum_upper ht o
  have low := CircleSharpDefect.optional_center_bound (show (0:ℝ)<1 by norm_num) (show 5≤A.card by omega) loc
  rw [ca] at low
  refine ⟨A,ca,loc,?_⟩
  rcases low with good | bad
  · omega
  · exact bad.1

/-- The exact all-order minimum is attained about any prescribed center,
and can lose one odd/even half-unit in just two residue classes. -/
theorem attainable (n : ℕ) (many : 5≤n) (o : Plane) :
    ∃A : Finset Plane, A.card=n ∧ (∀x∈A,x=o ∨ dist o x=1) ∧
      (rareDistances A).card=n/2-(if n%6≤1 then 1 else 0) := by
  classical
  by_cases small : n%6≤1
  · obtain ⟨A,size,loc,count⟩ := exceptional_witness n many (by omega) o
    exact ⟨A,size,loc,by rw [if_pos small];omega⟩
  · have hn : 0<n := by omega
    refine ⟨model n hn o,model_card n hn o,fun y hy => Or.inr (model_radius hn o hy),?_⟩
    rw [regular_attains_half hn o,if_neg small,Nat.sub_zero]

/-- The same formula bounds every finite Euclidean witness at every positive
radius. Together with attainable this is the sharp extremal count. -/
theorem lower {A : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r) (many : 5≤A.card)
    (onCircle : ∀x∈A,x=o ∨ dist o x=r) :
    A.card/2-(if A.card%6≤1 then 1 else 0)≤(rareDistances A).card := by
  have h:=CircleSharpDefect.optional_center_bound hr many onCircle
  split <;> omega

/-- Possible rare-label counts at the given order and circle center.
The radius may be any positive real number. -/
def counts (n : ℕ) (o : Plane) : Set ℕ :=
  {k | ∃A : Finset Plane, ∃r : ℝ, 0<r ∧ A.card=n ∧
    (∀x∈A,x=o ∨ dist o x=r) ∧ (rareDistances A).card=k}

/-- A single extremal statement gives membership as well as a lower
bound for every member of the realizable set of counts. -/
theorem sharp_minimum (n : ℕ) (many : 5≤n) (o : Plane) :
    IsLeast (counts n o) (n/2-(if n%6≤1 then 1 else 0)) := by
  obtain ⟨A,sizes,geometry,exactCount⟩ := attainable n many o
  constructor
  · exact ⟨A,1,by norm_num,sizes,geometry,exactCount⟩
  · intro k realized
    obtain ⟨S,r,positive,card,loc,hk⟩ := realized
    have bound := lower positive (show 5≤S.card by omega) loc
    rwa [card,hk] at bound

end Erdos132.OptionalCenterExtremum
#print axioms Erdos132.OptionalCenterExtremum.exceptional_witness
#print axioms Erdos132.OptionalCenterExtremum.attainable
#print axioms Erdos132.OptionalCenterExtremum.lower
#print axioms Erdos132.OptionalCenterExtremum.sharp_minimum
