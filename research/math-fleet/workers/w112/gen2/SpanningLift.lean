import Gluing
import CodimTree

/-! Gluing an enlargement of a lower-dimensional spanning tree back to its
original complex without accidentally reincorporating any omitted old ridge. -/
namespace W112.SpanningLift

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.CodimTree
open W01MO364725.Gluing

variable {m p : ℕ}

/-- Acyclic top-dimensional enlargement cannot reincorporate a simplex whose
entire boundary already fills in the retained complex. -/
theorem excluded_simplex {A B : Family m} (inc : A ⊆ B) (aa : Acyclic A)
    (ab : Acyclic B) (cap : ∀ r∈B, r.card≤p+2) {s : Face m}
    (sz : s.card=p+2) (absent : s∉A)
    (faces : ∀ t : Face m, t⊆s → t.card=p+1 → t∈A) : s∉B := by
  classical
  intro present
  let u : Face m → ℤ := fun t => if s=t then 1 else 0
  have hu : IsChain B (p+1) u := by
    intro t hn
    have eq : s=t := by by_contra ne;exact hn (by simp [u,ne])
    exact eq ▸ ⟨present,sz⟩
  have hb : IsChain A p (bd u) := by
    intro t hn
    obtain ⟨sub,hsize⟩ := bd_unit_support hn
    have ht : t.card=p+1 := by omega
    exact ⟨faces t sub ht,ht⟩
  obtain ⟨v,hv,bv⟩ := aa p (bd u) hb (bd_bd u)
  let w : Face m → ℤ := fun t => u t+(-1)*v t
  have hw : IsChain B (p+1) w := by
    intro t h
    by_cases eq : u t=0
    · have ne : v t≠0 := fun z => h (by simp [w,eq,z])
      exact ⟨inc (hv t ne).1,(hv t ne).2⟩
    · exact hu t eq
  have closed (t : Face m) : bd w t=0 := by
    dsimp [w]
    rw [bd_add_mul,bv]
    ring
  obtain ⟨f,hf,bf⟩ := ab (p+1) w hw closed
  have ef : f = fun _ => 0 := by
    funext t
    by_contra hn
    obtain ⟨mem,deg⟩ := hf t hn
    have le := cap t mem
    omega
  have vs : v s=0 := by by_contra ne;exact absent (hv s ne).1
  have eq := bf s
  simp [ef,bd,w,u,vs] at eq

/-- Any two acyclic enlargements with this spanning condition meet in exactly
the common subcomplex: every missing face at the smaller top grade already
has all its boundary in the common lattice. The old complex can be of any
higher dimension. -/
theorem spanning_intersection {A X B : Family m} (cx : IsComplex X)
    (ax : A ⊆ X) (ab : A ⊆ B) (aa : Acyclic A) (acyc : Acyclic B)
    (lower : ∀ s∈X, s.card≤p+1 → s∈A) (cap : ∀ s∈B, s.card≤p+2) : X ∩ B = A := by
  ext s
  constructor
  · intro hs
    obtain ⟨old,mem⟩ := Finset.mem_inter.mp hs
    by_cases low : s.card≤p+1
    · exact lower s old low
    have bound := cap s mem
    have sz : s.card=p+2 := by omega
    by_contra absent
    apply excluded_simplex ab aa acyc cap sz absent _ mem
    intro t sub dt
    have pos : t.Nonempty := Finset.card_pos.mp (by omega)
    exact lower t (cx.2 s old t pos sub) dt.le
  · intro hs
    exact Finset.mem_inter.mpr ⟨ax hs,ab hs⟩

/-- A same-ground extension of a spanning subcomplex can be lifted in any
higher original dimension. All new faces have at most p+2 vertices. -/
theorem attach_spanning_extension {n : ℕ} {A X B : Family m}
    (cx : IsComplex X) (dx : HasDim X n) (ax : Acyclic X)
    (old : A ⊆ X) (added : A ⊆ B) (aa : Acyclic A) (cb : IsComplex B) (ab : Acyclic B)
    (lower : ∀ s∈X, s.card≤p+1 → s∈A) (cap : ∀ s∈B, s.card≤p+2)
    (room : p+1≤n) (a : Fin m) (ha : {a}∈A) :
    X ⊆ X∪B ∧ IsComplex (X∪B) ∧ HasDim (X∪B) n ∧ Acyclic (X∪B) ∧
      ∀ s∈X∪B, p+2 < s.card → s∈X := by
  have overlap := spanning_intersection cx old added aa ab lower cap
  refine ⟨Finset.subset_union_left,isComplex_union cx cb,
    hasDim_union_of_card_le dx (fun s hs => by have h := cap s hs;omega),
    acyclic_union_of_inter cx cb a (old ha) (added ha) ax ab (by rw [overlap];exact aa),?_⟩
  intro s hs large
  rcases Finset.mem_union.mp hs with yes | new
  · exact yes
  · have h := cap s new
    omega

/-- An arbitrary same-dimensional acyclic enlargement of the retained tree
meets the old complex in exactly the tree. -/
theorem retained_intersection {X Q B : Family m} (cx : IsComplex X)
    (qdeg : ∀ r∈Q, r.card=p+2) (tree : Acyclic (retained X Q p))
    (inc : retained X Q p ⊆ B) (ab : Acyclic B) (cap : ∀ r∈B, r.card≤p+2) :
    X ∩ B = retained X Q p := by
  apply spanning_intersection cx (Finset.filter_subset _ _) inc tree ab _ cap
  intro s hs low
  refine Finset.mem_filter.mpr ⟨hs,by omega,?_⟩
  intro h
  have ds := qdeg s h
  omega

/-- An extension of any codimension-one integral tree restores the original
lower skeleton. No new original top simplices need to be introduced. -/
theorem extend_lower_from_tree {X Q B : Family m} (cx : IsComplex X)
    (dx : HasDim X (p+2)) (ax : Acyclic X) (a : Fin m) (va : {a}∈X)
    (qdeg : ∀ r∈Q, r.card=p+2) (tree : Acyclic (retained X Q p))
    (inc : retained X Q p ⊆ B) (cb : IsComplex B) (db : HasDim B (p+1))
    (ab : Acyclic B) (full : ∀ s : Face m, s.card=p+1 → s∈B) :
    ∃ Y : Family m, X⊆Y ∧ IsComplex Y ∧ HasDim Y (p+2) ∧ Acyclic Y ∧
      (∀ s : Face m, s.card=p+1 → s∈Y) ∧
      ∀ s∈Y, s.card=p+3 → s∈X := by
  have vb : {a}∈B := by
    apply inc
    refine Finset.mem_filter.mpr ⟨va,by simp,?_⟩
    intro h
    have eq := qdeg _ h
    rw [Finset.card_singleton] at eq
    omega
  have eq := retained_intersection cx qdeg tree inc ab db.2
  refine ⟨X ∪ B,Finset.subset_union_left, isComplex_union cx cb,
    hasDim_union_of_card_le dx (fun s hs => by have bound := db.2 s hs;omega),
    acyclic_union_of_inter cx cb a va vb ax ab (by rw [eq];exact tree),
    fun s h => Finset.mem_union_right _ (full s h),?_⟩
  intro s hs sz
  rcases Finset.mem_union.mp hs with old | added
  · exact old
  · have bound := db.2 s added
    omega

end W112.SpanningLift
