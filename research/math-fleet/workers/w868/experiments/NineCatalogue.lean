module
prelude
public import W868Draft.SevenCatalogueStep

@[expose] public section
namespace W868.NineCatalogue

open W868.SevenFamily

def HasFour {n : Nat} (R : Relation n) : Prop :=
  ∃ a b c d, R a b = true ∧ R a c = true ∧ R a d = true ∧
    R b c = true ∧ R b d = true ∧ R c d = true

def ThreeColourable {n : Nat} (R : Relation n) : Prop :=
  ∃ f : Fin n → Fin 3, ∀ i j, R i j = true → f i ≠ f j

def CoversFree (n count : Nat) (table : Fin count → Nat) : Prop :=
  ∀ R : Relation n, (∀ i, R i i = false) → (∀ i j, R i j = R j i) →
    ¬ HasFour R → ∃ k : Fin count, Represents (bits (table k)) R

def CoversOrThree (n count : Nat) (table : Fin count → Nat) : Prop :=
  ∀ R : Relation n, (∀ i, R i i = false) → (∀ i j, R i j = R j i) →
    ¬ HasFour R → ThreeColourable R ∨ ∃ k : Fin count, Represents (bits (table k)) R

theorem four_transport {n : Nat} {A B : Relation n}
    (ref : Represents A B) (h : HasFour A) : HasFour B := by
  obtain ⟨p,_,adj⟩ := ref
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd⟩ := h
  exact ⟨p a,p b,p c,p d,(adj _ _).trans ab,(adj _ _).trans ac,
    (adj _ _).trans ad,(adj _ _).trans bc,(adj _ _).trans bd,(adj _ _).trans cd⟩

theorem three_transport {n : Nat} {A B : Relation n}
    (ref : Represents A B) (h : ThreeColourable A) : ThreeColourable B := by
  obtain ⟨p,onto,adj⟩ := ref
  obtain ⟨f,proper⟩ := h
  let g (x : Fin n) := Classical.choose (onto x)
  have right (x : Fin n) : p (g x) = x := Classical.choose_spec (onto x)
  refine ⟨fun x => f (g x),?_⟩
  intro x y edge
  apply proper
  rw [←adj,right,right]
  exact edge

theorem filter_coverage {n a b : Nat} {old : Fin a → Nat} {next : Fin b → Nat}
    (cover : Covers n a old)
    (filter : ∀ k, HasFour (bits (n := n) (old k)) ∨ ∃ j, next j = old k) :
    CoversFree n b next := by
  intro R diag sym free
  obtain ⟨k,ref⟩ := cover R diag sym
  rcases filter k with four | ⟨j,same⟩
  · exact False.elim (free (four_transport ref four))
  · exact ⟨j,by simpa only [same] using ref⟩

theorem extension_rep {n : Nat} (R : Relation (n+1)) (E : Nat)
    (diag : ∀ i, R i i = false) (sym : ∀ i j, R i j = R j i)
    (ref : Represents (bits E) (fun i j : Fin n => R i.castSucc j.castSucc)) :
    ∃ m : Fin (2^n), Represents (extension n E m.val) R := by
  obtain ⟨p,onto,ph⟩ := ref
  obtain ⟨m,code⟩ := pack_bits (fun i => R ((p i).castSucc) (Fin.last n))
  refine ⟨m,?_⟩
  let q : Fin (n+1) → Fin (n+1) :=
    Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)
  refine ⟨q,?_,?_⟩
  · intro x
    induction x using Fin.lastCases with
    | last => exact ⟨Fin.last n,by simp [q]⟩
    | cast i =>
      obtain ⟨j,rfl⟩ := onto i
      exact ⟨j.castSucc,by simp [q]⟩
  · intro x y
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension] using diag (Fin.last n)
      | cast j =>
        simpa [q,extension,Nat.ne_of_lt j.isLt] using
          (sym (Fin.last n) ((p j).castSucc)).trans (code j).symm
    | cast i =>
      induction y using Fin.lastCases with
      | last => simpa [q,extension,Nat.ne_of_lt i.isLt] using (code i).symm
      | cast j =>
        have comparison : (i.castSucc != j.castSucc) = (i != j) :=
          Bool.eq_iff_iff.mpr
            (bne_iff_ne.trans ((not_congr Fin.castSucc_inj).trans bne_iff_ne.symm))
        simpa [q,extension,Nat.ne_of_lt i.isLt,Nat.ne_of_lt j.isLt,bits,comparison] using ph i j

theorem restrict_free {n : Nat} {R : Relation (n+1)} (free : ¬ HasFour R) :
    ¬ HasFour (fun i j : Fin n => R i.castSucc j.castSucc) := by
  intro ⟨a,b,c,d,edges⟩
  exact free ⟨a.castSucc,b.castSucc,c.castSucc,d.castSucc,edges⟩

theorem advance_free {n a b : Nat} {old : Fin a → Nat} {next : Fin b → Nat}
    (cover : CoversFree n a old)
    (step : ∀ k (m : Fin (2^n)), HasFour (extension n (old k) m.val) ∨
      ∃ j, Represents (bits (next j)) (extension n (old k) m.val)) :
    CoversFree (n+1) b next := by
  intro R diag sym free
  obtain ⟨k,ref⟩ := cover (fun i j => R i.castSucc j.castSucc)
    (fun i => diag i.castSucc) (fun i j => sym i.castSucc j.castSucc) (restrict_free free)
  obtain ⟨m,extended⟩ := extension_rep R (old k) diag sym ref
  rcases step k m with four | ⟨j,chosen⟩
  · exact False.elim (free (four_transport extended four))
  · exact ⟨j,rep_trans chosen extended⟩

theorem advance_terminal {n a b : Nat} {old : Fin a → Nat} {next : Fin b → Nat}
    (cover : CoversFree n a old)
    (step : ∀ k (m : Fin (2^n)), HasFour (extension n (old k) m.val) ∨
      ThreeColourable (extension n (old k) m.val) ∨
      ∃ j, Represents (bits (next j)) (extension n (old k) m.val)) :
    CoversOrThree (n+1) b next := by
  intro R diag sym free
  obtain ⟨k,ref⟩ := cover (fun i j => R i.castSucc j.castSucc)
    (fun i => diag i.castSucc) (fun i j => sym i.castSucc j.castSucc) (restrict_free free)
  obtain ⟨m,extended⟩ := extension_rep R (old k) diag sym ref
  rcases step k m with four | three | ⟨j,chosen⟩
  · exact False.elim (free (four_transport extended four))
  · exact Or.inl (three_transport extended three)
  · exact Or.inr ⟨j,rep_trans chosen extended⟩

def permAt (n w : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨((w >>> (4*i.val)) % 16) % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def PermutationOK (n old m new p inv : Nat) : Prop :=
  (∀ x : Fin (n+1), permAt n p (permAt n inv x) = x) ∧
  (∀ i j : Fin (n+1), extension n old m (permAt n p i) (permAt n p j) = bits new i j)

instance (n old m new p inv : Nat) : Decidable (PermutationOK n old m new p inv) := by
  unfold PermutationOK
  infer_instance

theorem checked_permutation {n old m new p inv : Nat}
    (ok : PermutationOK n old m new p inv) :
    Represents (bits new) (extension n old m) :=
  ⟨permAt n p,fun x => ⟨permAt n inv x,ok.1 x⟩,ok.2⟩

end W868.NineCatalogue

#print axioms W868.NineCatalogue.filter_coverage
#print axioms W868.NineCatalogue.advance_free
#print axioms W868.NineCatalogue.advance_terminal
#print axioms W868.NineCatalogue.checked_permutation
