import W390FaceLaw
import W390SevenPattern

/-! A seven-vertex split graph excluded from every pivot link of a clean triple system. -/

namespace W390SevenObstruction

open W390LinkVC W390SevenPattern
open W390SplitLink (Legal)

private def value (i j : Fin 7) : ℕ :=
  if ({i,j} : Finset (Fin 7)) ∈ patternEdges then 1 else 0

private theorem forced_by_link (x : Fin 2) (t : ℕ) (ht : t = 1 ∨ t = 3)
    (law : Legal (t + x.val)) : x.val = if t = 1 then 1 else 0 := by
  have single := law.1
  have tet := law.2
  have bound := x.isLt
  rcases ht with rfl | rfl <;> norm_num <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- After forcing pivot faces, these nine quartet conditions remain. The
seventh identifies s and t. If both are one the last two force c and d
to zero, contradicting the sixth. If both are zero the first two force
u and v to one, and the fourth and fifth contradict the third. -/
private theorem incompatible : ∀ a b c d u v s t : Fin 2,
    Legal (0 + 1 + u.val + s.val) →
    Legal (0 + 1 + v.val + t.val) →
    Legal (0 + a.val + b.val + 1) →
    Legal (a.val + u.val + 1 + 1) →
    Legal (b.val + v.val + 1 + 1) →
    Legal (0 + c.val + d.val + 1) →
    Legal (0 + s.val + t.val + 0) →
    Legal (c.val + s.val + 1 + 1) →
    Legal (d.val + t.val + 1 + 1) → False := by
  intro a b c d u v s t hu hv hab hau hbv hcd hst hcs hdt
  have same : s.val = t.val := by
    have hs := s.isLt
    have ht := t.isLt
    have h := hst.1
    omega
  by_cases hs : s.val = 0
  · have hu1 : u.val = 1 := by
      have h := hu.1
      have hi := u.isLt
      omega
    have hv1 : v.val = 1 := by
      have h := hv.1
      have hi := v.isLt
      omega
    have ha0 : a.val = 0 := by
      have h := hau.2
      have hi := a.isLt
      omega
    have hb0 : b.val = 0 := by
      have h := hbv.2
      have hi := b.isLt
      omega
    have h := hab.1
    omega
  · have hs1 : s.val = 1 := by
      have hi := s.isLt
      omega
    have hc0 : c.val = 0 := by
      have h := hcs.2
      have hi := c.isLt
      omega
    have hd0 : d.val = 0 := by
      have h := hdt.2
      have hi := d.isLt
      omega
    have h := hcd.1
    omega

/-- Nine nonpivot quartets suffice to exclude the given pivot link. -/
def coreQuartets : Finset (Finset (Fin 7)) :=
  {{0,1,2,6}, {0,1,3,6}, {0,2,3,4}, {0,2,4,6}, {0,3,4,6},
   {1,2,3,5}, {1,2,3,6}, {1,2,5,6}, {1,3,5,6}}

/-- In addition to the pivot quartets, only the nine listed nonpivot tests are needed. -/
theorem impossible_at {V : Type*} {e : V → V → V → Fin 2} (p : V) (v : Fin 7 → V)
    (pivot : ∀ i j k : Fin 7, i < j → j < k → Legal
      ((e p (v i) (v j) : ℕ) + e p (v i) (v k) + e p (v j) (v k) + e (v i) (v j) (v k)))
    (core : ∀ i j k l : Fin 7, i < j → j < k → k < l →
      ({i,j,k,l} : Finset (Fin 7)) ∈ coreQuartets → Legal
        ((e (v i) (v j) (v k) : ℕ) + e (v i) (v j) (v l) +
          e (v i) (v k) (v l) + e (v j) (v k) (v l))) :
    ¬ ∀ i j : Fin 7, i < j →
      (e p (v i) (v j) : ℕ) = if ({i,j} : Finset (Fin 7)) ∈ patternEdges then 1 else 0 := by
  intro trace
  change ∀ i j : Fin 7, i < j → (e p (v i) (v j) : ℕ) = value i j at trace
  let f (i j k : Fin 7) := e (v i) (v j) (v k)
  have forced (i j k : Fin 7) (t : ℕ) (hij : i < j) (hjk : j < k)
      (count : value i j + value i k + value j k = t) (ht : t = 1 ∨ t = 3) :
      (f i j k : ℕ) = if t = 1 then 1 else 0 := by
    apply forced_by_link _ _ ht
    simpa only [trace i j hij, trace i k (lt_trans hij hjk), trace j k hjk, count]
      using pivot i j k hij hjk
  have quartet (i j k l : Fin 7) (hij : i < j) (hjk : j < k) (hkl : k < l)
      (member : ({i,j,k,l} : Finset (Fin 7)) ∈ coreQuartets) :
      Legal ((f i j k : ℕ) + f i j l + f i k l + f j k l) :=
    core i j k l hij hjk hkl member
  have zero012 : (f 0 1 2 : ℕ) = 0 :=
    forced 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have zero013 : (f 0 1 3 : ℕ) = 0 :=
    forced 0 1 3 3 (by decide) (by decide) (by decide) (by decide)
  have zero023 : (f 0 2 3 : ℕ) = 0 :=
    forced 0 2 3 3 (by decide) (by decide) (by decide) (by decide)
  have zero123 : (f 1 2 3 : ℕ) = 0 :=
    forced 1 2 3 3 (by decide) (by decide) (by decide) (by decide)
  have one234 : (f 2 3 4 : ℕ) = 1 :=
    forced 2 3 4 1 (by decide) (by decide) (by decide) (by decide)
  have one235 : (f 2 3 5 : ℕ) = 1 :=
    forced 2 3 5 1 (by decide) (by decide) (by decide) (by decide)
  have one016 : (f 0 1 6 : ℕ) = 1 :=
    forced 0 1 6 1 (by decide) (by decide) (by decide) (by decide)
  have zero236 : (f 2 3 6 : ℕ) = 0 :=
    forced 2 3 6 3 (by decide) (by decide) (by decide) (by decide)
  have one046 : (f 0 4 6 : ℕ) = 1 :=
    forced 0 4 6 1 (by decide) (by decide) (by decide) (by decide)
  have one246 : (f 2 4 6 : ℕ) = 1 :=
    forced 2 4 6 1 (by decide) (by decide) (by decide) (by decide)
  have one346 : (f 3 4 6 : ℕ) = 1 :=
    forced 3 4 6 1 (by decide) (by decide) (by decide) (by decide)
  have one156 : (f 1 5 6 : ℕ) = 1 :=
    forced 1 5 6 1 (by decide) (by decide) (by decide) (by decide)
  have one256 : (f 2 5 6 : ℕ) = 1 :=
    forced 2 5 6 1 (by decide) (by decide) (by decide) (by decide)
  have one356 : (f 3 5 6 : ℕ) = 1 :=
    forced 3 5 6 1 (by decide) (by decide) (by decide) (by decide)
  apply incompatible (f 0 2 4) (f 0 3 4) (f 1 2 5) (f 1 3 5)
    (f 0 2 6) (f 0 3 6) (f 1 2 6) (f 1 3 6)
  · simpa only [zero012, one016] using quartet 0 1 2 6 (by decide) (by decide) (by decide) (by decide)
  · simpa only [zero013, one016] using quartet 0 1 3 6 (by decide) (by decide) (by decide) (by decide)
  · simpa only [zero023, one234] using quartet 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
  · simpa only [one046, one246] using quartet 0 2 4 6 (by decide) (by decide) (by decide) (by decide)
  · simpa only [one046, one346] using quartet 0 3 4 6 (by decide) (by decide) (by decide) (by decide)
  · simpa only [zero123, one235] using quartet 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  · simpa only [zero123, zero236] using quartet 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  · simpa only [one156, one256] using quartet 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
  · simpa only [one156, one356] using quartet 1 3 5 6 (by decide) (by decide) (by decide) (by decide)

/-- The prescribed clique on 0,1,2,3 and three independent vertices with
clique neighborhoods {0}, {1} and {2,3} cannot occur in a clean link. -/
theorem impossible {V : Type*} {e : V → V → V → Fin 2} (clean : CleanLaw e)
    (p : V) (v : Fin 7 → V) :
    ¬ ∀ i j : Fin 7, i < j →
      (e p (v i) (v j) : ℕ) = if ({i,j} : Finset (Fin 7)) ∈ patternEdges then 1 else 0 :=
  impossible_at p v (fun i j k _ _ => clean p (v i) (v j) (v k))
    (fun i j k l _ _ _ _ => clean (v i) (v j) (v k) (v l))

/-- The obstruction in the hypergraph's own unordered edge-membership relation. -/
theorem absent_on_clean_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : Finset (Finset V)) (uniform : G ⊆ Finset.univ.powersetCard 3)
    (C : Finset V) (clean : W390Clone.CleanOn G C) (p : V) (hp : p ∈ C)
    (v : Fin 7 → V) (hv : ∀ i, v i ∈ C) :
    ¬ ∀ i j : Fin 7, i < j →
      (({p,v i,v j} : Finset V) ∈ G ↔ ({i,j} : Finset (Fin 7)) ∈ patternEdges) := by
  intro trace
  have law := W390FaceLaw.law_of_clean_samples G uniform C clean
    (fun u : ↥C => u.val) (fun u => u.property)
  apply impossible law (⟨p,hp⟩ : ↥C) (fun i => ⟨v i,hv i⟩)
  intro i j hij
  change (W390FaceLaw.bit G p (v i) (v j) : ℕ) = value i j
  by_cases h : ({i,j} : Finset (Fin 7)) ∈ patternEdges
  · simp [value, W390FaceLaw.bit, h, (trace i j hij).mpr h]
  · have absent : ({p,v i,v j} : Finset V) ∉ G := fun he => h ((trace i j hij).mp he)
    simp [value, W390FaceLaw.bit, h, absent]

end W390SevenObstruction
