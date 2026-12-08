import ElevenSixHall

namespace Erdos132.ElevenSixMaximum
open Finset Erdos132.PlanarGram (Plane)
open Erdos132.FieldTables (avoids)
open Erdos132.DiameterIndependentHalf (nbr Upper)
open OMA.S_erdos_132 (pairMultiplicity)

private theorem prepend_inj {α : Type*} {n : ℕ} (a : α) (g : Fin n → α)
    (inj : Function.Injective g) (fresh : ∀ i,a≠g i) :
    Function.Injective (Fin.cases (motive:=fun _ => α) a g) := by
  intro i j eq
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact (fresh _ eq).elim
  · exact (fresh _ eq.symm).elim
  · exact congrArg Fin.succ (inj eq)

private theorem pack {A L R : Finset Plane} {a b : Plane} {d : ℝ}
    (aA : a∈A) (bA : b∈A) (ab : a≠b) (edge : dist a b=d)
    (lA : L⊆A) (rA : R⊆A) (dis : Disjoint L R) (aL : a∉L) (aR : a∉R)
    (bL : b∉L) (bR : b∉R) (leftSize : L.card=4)
    (g : L → Plane) (ginj : Function.Injective g) (hit : ∀ u, g u∈R ∧ dist (u:Plane) (g u)=d) :
    ∃ f : (Fin 5 × Bool) ↪ Plane, (∀ t,f t∈A) ∧
      ∀ i,dist (f (i,false)) (f (i,true))=d := by
  classical
  let e : Fin 4 ≃ L := (Finset.equivFinOfCardEq leftSize).symm
  let l : Fin 4 → Plane := fun i => (e i : Plane)
  let r : Fin 4 → Plane := fun i => g (e i)
  have memL (i) : l i∈L := (e i).property
  have memR (i) : r i∈R := (hit (e i)).1
  let u : Fin 5 → Plane := Fin.cases a l
  let v : Fin 5 → Plane := Fin.cases b r
  have iu : Function.Injective u := prepend_inj a l
    (fun _ _ h => e.injective (Subtype.ext h)) (fun i h => aL (h.symm ▸ memL i))
  have iv : Function.Injective v := prepend_inj b r (ginj.comp e.injective)
    (fun i h => bR (h.symm ▸ memR i))
  have cross (i j) : u i≠v j := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact ab
    · exact fun h => aR (h.symm ▸ memR _)
    · exact fun h => bL (h ▸ memL _)
    · exact fun h => Finset.disjoint_left.mp dis (memL _) (h.symm ▸ memR _)
  let f (t : Fin 5 × Bool) := if t.2 then v t.1 else u t.1
  have fi : Function.Injective f := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    cases s <;> cases t
    · exact Prod.ext (iu h) rfl
    · exact (cross _ _ h).elim
    · exact (cross _ _ h.symm).elim
    · exact Prod.ext (iv h) rfl
  refine ⟨⟨f,fi⟩,?_,?_⟩
  · rintro ⟨i,t⟩
    cases t <;> cases i using Fin.cases
    · exact aA
    · exact lA (memL _)
    · exact bA
    · exact rA (memR _)
  · intro i
    cases i using Fin.cases
    · exact edge
    · exact (hit (e _)).2

/-- Every eleven-site configuration with at most seven diameters and no
diameter-free seven-set has five pairwise disjoint actual diameter edges. -/
theorem five_pairs (A : Finset Plane) (d : ℝ) (pos : 0<d) (upper : Upper A d)
    (size : A.card=11) (small : pairMultiplicity A d≤7)
    (cap : ∀ T⊆A, avoids T d → T.card≤6) :
    ∃ f : (Fin 5 × Bool) ↪ Plane, (∀ t,f t∈A) ∧
      ∀ i,dist (f (i,false)) (f (i,true))=d := by
  classical
  obtain ⟨a,aA,one⟩ := exists_leaf A d pos upper size small cap
  obtain ⟨b,only⟩ := Finset.card_eq_one.mp one
  have member : b∈nbr A d a := by rw [only]; exact Finset.mem_singleton_self _
  obtain ⟨bA,edge⟩ := Finset.mem_filter.mp member
  have ab : a≠b := by rintro rfl; exact pos.ne (by simpa using edge)
  have leaf (z) (zA : z∈A) (e : dist a z=d) : z=b := by
    have mem : z∈nbr A d a := Finset.mem_filter.mpr ⟨zA,e⟩
    rw [only] at mem
    exact Finset.mem_singleton.mp mem
  obtain ⟨L,R,lA,rA,dis,aL,aR,bL,bR,lf,rf,sum⟩ :=
    Erdos132.DiameterIndependentHalf.split_ends aA bA ab edge upper
  have atMost (T : Finset Plane) (sub : T⊆A) (aOut : a∉T) (bOut : b∉T) (safe : avoids T d) :
      T.card≤5 := by
    have ext := insert_free safe (fun z hz h => bOut ((leaf z (sub hz) h) ▸ hz))
    have bound := cap _ (Finset.insert_subset_iff.mpr ⟨aA,sub⟩) ext
    rw [Finset.card_insert_of_notMem aOut] at bound
    omega
  have lc := atMost L lA aL bL lf
  have rc := atMost R rA aR bR rf
  by_cases lfour : L.card=4
  · have rfive : R.card=5 := by omega
    obtain ⟨g,inj,hit⟩ := hall_four aA lA rA dis aL aR bL bR lf rf rfive leaf cap
    exact pack aA bA ab edge lA rA dis aL aR bL bR lfour g inj hit
  · have lfive : L.card=5 := by omega
    have rfour : R.card=4 := by omega
    obtain ⟨g,inj,hit⟩ := hall_four aA rA lA dis.symm aR aL bR bL rf lf lfive leaf cap
    exact pack aA bA ab edge rA lA dis.symm aR aL bR bL rfour g inj hit

end Erdos132.ElevenSixMaximum
#print axioms Erdos132.ElevenSixMaximum.five_pairs
