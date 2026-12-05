import StoppingFamilies

/-! Three-density obstruction at every nontrivial intermediate rank, using
the registered signed chains and the physical stopping condition of maximality. -/
namespace W112.ThreeDensity
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

/-- A missing p-face in a maximal n-dimensional acyclic extension forces at
least 3(m-p) missing p-faces, even when earlier layers are incomplete. -/
theorem count_of_maximal {m n p : ℕ} {Y : Family m} (hp : 2 ≤ p) (pn : p≤n)
    (room : 2 ≤ m-p) (hY : IsComplex Y) (hd : HasDim Y n) (ha : Acyclic Y)
    (vertices : ∀ v : Fin m,{v}∈Y)
    (maximal : ∀ Z : Family m,Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (nonempty : (missing Y p).Nonempty) : 3*(m-p) ≤ (missing Y p).card := by
  classical
  by_cases lower : ∀ s : Face m,s.card=p-1 → s∈Y
  · obtain ⟨e,he⟩ := nonempty
    obtain ⟨de,absent⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨T,dt,odd⟩ := exists_odd_missing_coface hp ha lower de absent
    have shift : p-1+1=p := by omega
    have stop : Stopping (missing Y p) := by
      have st := missing_stops (d:=p-1) hY hd ha (by omega) maximal
      rwa [shift] at st
    apply cost_of_odd hp room ha lower _ dt odd
    intro s hs v off
    obtain ⟨q,hq,vq,qs⟩ := stop s hs v off
    exact ⟨q,hq,fun eq => off (eq ▸ vq),qs⟩
  · push Not at lower
    obtain ⟨e,de,absent⟩ := lower
    have p3 : 3≤p := by
      by_contra! small
      obtain ⟨v,eq⟩ := Finset.card_eq_one.mp (show e.card=1 by omega)
      exact absent (eq ▸ vertices v)
    have shift : p-2+1=p-1 := by omega
    have stop : Stopping (missing Y (p-1)) := by
      have st := missing_stops (d:=p-2) hY hd ha (by omega) maximal
      rwa [shift] at st
    have he : e∈missing Y (p-1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,absent⟩
    have ext : 1<eᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,de];omega
    obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp ext
    have ue := Finset.mem_compl.mp hu
    have ve := Finset.mem_compl.mp hv
    obtain ⟨a,has,ua,_⟩ := stop e he u ue
    obtain ⟨b,hbs,vb,bs⟩ := stop e he v ve
    obtain ⟨da,ax⟩ := (Finset.mem_filter.mp has).2
    obtain ⟨db,bx⟩ := (Finset.mem_filter.mp hbs).2
    have ab : a≠b := by
      intro eq
      exact (Finset.mem_insert.mp (bs (eq ▸ ua))).elim uv ue
    exact three_lower_count hp (by omega) hY de da db absent ax bx
      (fun eq => ue (eq ▸ ua)) (fun eq => ve (eq ▸ vb)) ab

end W112.ThreeDensity
