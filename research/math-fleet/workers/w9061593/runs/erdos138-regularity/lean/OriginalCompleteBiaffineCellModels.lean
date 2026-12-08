import OriginalRebasedBiaffineCell

namespace E138Regularity.PhysicalProbeSampling

/-- All the original sites surviving the height-pair cover on one
rebased horizontal cell obey a bounded list of vector biaffine maps.
Two endpoint values and the site itself use the very same original
vertical row law, including when a rebased block crosses the parent
boundary and only some of its horizontal positions survive. -/
theorem original_complete_biaffine_cell_models {p P W H n L : ℕ}
    [Fact p.Prime] [NeZero P] {G I : Type*} [AddCommGroup G]
    (F : G → Fin H → I → ZMod p) (a q : G) (x : Fin L → ZMod P)
    (S E : Finset (Fin W × Fin H)) (D : Fin n → Finset (ZMod P)) (s t : Fin n → Fin H)
    (diff : ∀ i, s i≠t i) (verticalFits : H≤p)
    (endpoints : ∀ i z, z ∈ D i → ∃ k : Fin W,
      z.val=k.val ∧ (k,s i) ∈ S ∧ (k,t i) ∈ S)
    (covered : ∀ w ∈ S, w ∈ E ∨ ∃ i, ((w.1.val:ℕ):ZMod P) ∈ D i)
    (rows : ∀ k : Fin W, ∃ c m : I → ZMod p, ∀ h, (k,h) ∈ S → ∀ v,
      F (a+k.val • q) h v=c v+(h.val:ZMod p)*m v)
    (affine : ∀ i, ∃ c₀ e₀ c₁ e₁ : I → ZMod p, ∀ j, x j ∈ D i →
      F (a+(x j).val • q) (s i)=c₀+j.val • e₀ ∧ F (a+(x j).val • q) (t i)=c₁+j.val • e₁) :
    ∃ A B C T : Fin n → I → ZMod p, ∀ (j : Fin L) (k : Fin W) (h : Fin H),
      (x j).val=k.val → (k,h) ∈ S → (k,h) ∉ E → ∃ i, ∀ v,
        F (a+k.val • q) h v=A i v+(j.val:ZMod p)*B i v+(h.val:ZMod p)*C i v+
          ((j.val:ZMod p)*(h.val:ZMod p))*T i v := by
  classical
  let M (i : Fin n) : Set (Fin L × Fin H) :=
    {z | ∃ k : Fin W, (x z.1).val=k.val ∧ (k,z.2) ∈ S ∧ x z.1 ∈ D i}
  have byPair (i : Fin n) : ∃ A B C T : I → ZMod p, ∀ j h, (j,h) ∈ M i → ∀ v,
      F (a+(x j).val • q) h v=A v+(j.val:ZMod p)*B v+(h.val:ZMod p)*C v+
        ((j.val:ZMod p)*(h.val:ZMod p))*T v := by
    obtain ⟨c₀,e₀,c₁,e₁,both⟩ := affine i
    refine original_rebased_biaffine_cell F a q x (s i) (t i) (diff i) verticalFits
      (M i) (D i) ?_ ?_ c₀ e₀ c₁ e₁ both
    · rintro j h ⟨_,_,_,hit⟩
      exact hit
    · rintro j h ⟨k,eq,site,hit⟩
      obtain ⟨k',eq',atS,atT⟩ := endpoints i _ hit
      have same : k'=k := Fin.ext (eq'.symm.trans eq)
      subst k'
      obtain ⟨c,m,onRow⟩ := rows k
      rw [eq]
      exact ⟨c,m,fun v => ⟨onRow h site v,onRow (s i) atS v,onRow (t i) atT v⟩⟩
  choose A B C T model using byPair
  refine ⟨A,B,C,T,?_⟩
  intro j k h eq site survives
  obtain ⟨i,hi⟩ := (covered (k,h) site).resolve_left survives
  have rep : (x j:ZMod P)=((k.val:ℕ):ZMod P) := by
    rw [←eq,ZMod.natCast_zmod_val]
  have hm : (j,h) ∈ M i := ⟨k,eq,site,rep.symm ▸ hi⟩
  refine ⟨i,fun v => ?_⟩
  simpa only [eq] using model i j h hm v

end E138Regularity.PhysicalProbeSampling
