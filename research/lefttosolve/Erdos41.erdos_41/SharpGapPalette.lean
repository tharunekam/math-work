module
prelude
public import UnfoldedGapBanach
public import GapTranslateFibres

@[expose] public section
namespace Erdos41.SharpGapPalette

/-- Each role tag can occupy each permitted output once. The palette and tags are arbitrary. -/
theorem charge (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (T G V : Finset Nat) (tags : Finset Bool) (z : Nat → Nat)
    (old : ∀ x ∈ T, x ∈ A) (edges : ∀ d ∈ G, 0 < d ∧ z d ∈ A ∧ z d+d ∈ A)
    (cover : ∀ d ∈ G, ∀ x ∈ T, x ≠ z d → x+d ∈ V ∧ decide (x ≤ z d+d) ∈ tags) :
    (T.card-1)*G.card ≤ tags.card*V.card := by
  classical
  let D := G.sigma fun d => T.erase (z d)
  let F (w : (d : Nat) × Nat) : Bool × Nat := (decide (w.2 ≤ z w.1+w.1), w.2+w.1)
  have data {d x : Nat} (mem : Sigma.mk d x ∈ D) : d ∈ G ∧ x ≠ z d ∧ x ∈ T := by
    obtain ⟨hd,hx⟩ := Finset.mem_sigma.mp mem
    exact ⟨hd,Finset.mem_erase.mp hx⟩
  have maps : Set.MapsTo F (D : Set _) (↑(tags ×ˢ V : Finset (Bool × Nat)) : Set _) := by
    rintro ⟨d,x⟩ mem
    obtain ⟨hd,ne,ht⟩ := data mem
    obtain ⟨v,t⟩ := cover d hd x ht ne
    exact Finset.mem_product.mpr ⟨t,v⟩
  have inj : Set.InjOn F (D : Set _) := by
    rintro ⟨d,x⟩ first ⟨e,y⟩ second eq
    obtain ⟨hd,ne,ht⟩ := data first
    obtain ⟨he,_,hu⟩ := data second
    obtain ⟨pos,za,va⟩ := edges d hd
    obtain ⟨_,wa,ba⟩ := edges e he
    have side := congrArg Prod.fst eq
    change decide (x≤z d+d) = decide (y≤z e+e) at side
    have val := congrArg Prod.snd eq
    change x+d=y+e at val
    obtain ⟨xy,uv,zw⟩ := MixedShellCharge.marked (UnfoldedMixedShellCharge.unique A B)
      (old x ht) va (old y hu) ba za wa ne.symm (by omega) (by omega) side
    have de : d=e := by omega
    subst e
    subst y
    rfl
  have cap := Finset.card_le_card_of_injOn F maps inj
  have count := Finset.sum_le_sum (s := G) (fun (d : Nat) _ =>
    (Finset.pred_card_le_card_erase : T.card-1≤(T.erase (z d)).card))
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at count
  apply count.trans
  simpa [D,Finset.card_sigma] using cap

/-- Locations of a finite interval outside the original set. -/
noncomputable def available (A : Set Nat) (l u : Nat) : Finset Nat := by
  classical
  exact (Finset.Icc l u).filter (fun y => y ∉ A)

/-- Old sites delete positions in the output palette, and separated windows need one tag. -/
theorem holes (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (T G : Finset Nat) (L h K H : Nat) (z : Nat → Nat)
    (anchors : ∀ x ∈ T, x ∈ A ∧ L ≤ x ∧ x ≤ L+h)
    (gaps : ∀ d ∈ G, 0<d ∧ K≤d ∧ d≤K+H ∧ z d∈A ∧ z d+d∈A) :
    (T.card-1)*G.card ≤ (if L+h≤K then 1 else 2) *
      (available A (L+K) (L+K+h+H)).card := by
  classical
  let V := (Finset.Icc (L+K) (L+K+h+H)).filter (fun y => y ∉ A)
  let tags : Finset Bool := if L+h≤K then {true} else Finset.univ
  have cap := charge A B T G V tags z (fun x hx => (anchors x hx).1) (by
    intro d hd
    obtain ⟨pos,_,_,za,va⟩ := gaps d hd
    exact ⟨pos,za,va⟩) (by
    intro d hd x ht ne
    obtain ⟨pos,k,hi,za,va⟩ := gaps d hd
    obtain ⟨xa,l,upper⟩ := anchors x ht
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      exact fun lands => ne ((GapTranslateFibres.hits (UnfoldedMixedShellCharge.unique A B)
        xa za va pos).mp lands)
    · by_cases sep : L+h≤K
      · have order : x≤z d+d := by omega
        simp [tags,sep,order]
      · simp only [tags,if_neg sep]
        exact Finset.mem_univ _)
  by_cases sep : L+h≤K <;> simpa [tags,V,available,sep] using cap
end Erdos41.SharpGapPalette
#print axioms Erdos41.SharpGapPalette.charge
#print axioms Erdos41.SharpGapPalette.holes
