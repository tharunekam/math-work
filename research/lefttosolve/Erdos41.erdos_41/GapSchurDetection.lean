module
prelude
public import GapSchurMaps

@[expose] public section
namespace Erdos41.GapSchurDetection
open LocalGapIntervals GapSchurMaps

private theorem arc {P : Nat → Prop} {x y : Nat} (hx : P x) (hy : P y)
    (lt : x<y) : Gap P (y-x) := ⟨x,y,hx,hy,lt,by omega⟩

private def Realizes (P Q : Nat → Prop) (F J : Nat → Nat) : Prop :=
  (∀x,P x → Q (J x)) ∧
  ((∀{x y},P x → P y → x<y → J x+F (y-x)=J y) ∨
   (∀{x y},P x → P y → x<y → J y+F (y-x)=J x))

private theorem detected {P Q : Nat → Prop} {F J : Nat → Nat}
    (uniq : ListTripleBridge.Unique Q) (maps : Maps P Q F) (embedding : Realizes P Q F J) :
    ListTripleBridge.Unique P := by
  obtain ⟨land,orient⟩ := embedding
  have gapPos {x y : Nat} (px : P x) (py : P y) (xy : x<y) : 0<F (y-x) := by
    obtain ⟨u,v,_,_,uv,he⟩ := maps.positive _ (arc px py xy)
    omega
  have inj {x y : Nat} (px : P x) (py : P y) (same : J x=J y) : x=y := by
    by_cases xy : x<y
    · have pos := gapPos px py xy
      rcases orient with asc|desc
      · have h := asc px py xy
        omega
      · have h := desc px py xy
        omega
    · by_cases yx : y<x
      · have pos := gapPos py px yx
        rcases orient with asc|desc
        · have h := asc py px yx
          omega
        · have h := desc py px yx
          omega
      · omega
  apply (GapPathOnly.iff_paths P).mpr
  intro a b c d e f ha hb hc hd he hf ab cd ef sum
  have eq : (b-a)+(d-c)=f-e := by omega
  have target := maps.add _ _ (arc ha hb ab) (arc hc hd cd) (eq.symm ▸ arc he hf ef)
  rw [eq] at target
  have g₁ := gapPos ha hb ab
  have g₂ := gapPos hc hd cd
  have g₃ := gapPos he hf ef
  rcases orient with asc|desc
  · have h₁ := asc ha hb ab
    have h₂ := asc hc hd cd
    have h₃ := asc he hf ef
    have chain := PositiveGapGeometry.schur_chain uniq (land _ ha) (land _ hb)
      (land _ hc) (land _ hd) (land _ he) (land _ hf) (by omega) (by omega) (by omega) (by omega)
    rcases chain with ⟨x,y,z⟩|⟨x,y,z⟩
    · exact Or.inl ⟨inj he ha x,inj hb hc y,inj hd hf z⟩
    · exact Or.inr ⟨inj he hc x,inj hd ha y,inj hb hf z⟩
  · have h₁ := desc ha hb ab
    have h₂ := desc hc hd cd
    have h₃ := desc he hf ef
    have chain := PositiveGapGeometry.schur_chain uniq (land _ hb) (land _ ha)
      (land _ hd) (land _ hc) (land _ hf) (land _ he) (by omega) (by omega) (by omega) (by omega)
    rcases chain with ⟨x,y,z⟩|⟨x,y,z⟩
    · exact Or.inr ⟨(inj hc he z).symm,(inj ha hd y).symm,(inj hf hb x).symm⟩
    · exact Or.inl ⟨(inj ha he z).symm,(inj hc hb y).symm,(inj hf hd x).symm⟩

private theorem up {P Q : Nat → Prop} {F : Nat → Nat} (h : Maps P Q F) (p0 : P 0)
    (b : Nat) (land : ∀x,P x → Q (b+F x)) : Realizes P Q F (fun x => b+F x) := by
  refine ⟨land,Or.inl ?_⟩
  intro x y px py xy
  change (b+F x) + F (y-x) = b + F y
  have eq := difference h p0 px py xy
  omega

/-- Existence of any positive-gap Schur homomorphism to an ordinary
B₃ row detects ordinary B₃ for a bounded source row with three sites.
No injectivity or preservation of nonrelations is assumed. -/
theorem bounded {P Q : Nat → Prop} {F : Nat → Nat}
    (uniq : ListTripleBridge.Unique Q) (h : Maps P Q F) (p0 : P 0)
    {p T : Nat} (pp : P p) (pT : P T) (lp : 0<p) (pt : p<T)
    (bound : ∀x,P x → x≤T) : ListTripleBridge.Unique P := by
  obtain ⟨b,land|land⟩ := bounded_embedding uniq h p0 pp pT lp pt bound
  · exact detected uniq h (up h p0 b land)
  · apply detected uniq h (J := fun x => b+(F T-F x))
    refine ⟨land,Or.inr ?_⟩
    intro x y px py xy
    change (b+(F T-F y)) + F (y-x) = b+(F T-F x)
    have eq := difference h p0 px py xy
    have cy : F y≤F T := by
      by_cases yt : y=T
      · subst y
        omega
      · have lt := increasing h p0 py pT (show y<T from by have cap := bound y py; omega)
        omega
    omega

/-- The same detection statement for unbounded one-sided sources. -/
theorem infinite {P Q : Nat → Prop} {F : Nat → Nat}
    (uniq : ListTripleBridge.Unique Q) (h : Maps P Q F) (p0 : P 0)
    (inf : InfiniteGapInclusion.Unbounded P) : ListTripleBridge.Unique P := by
  obtain ⟨b,land⟩ := infinite_embedding uniq h p0 inf
  exact detected uniq h (up h p0 b land)

end Erdos41.GapSchurDetection
#print axioms Erdos41.GapSchurDetection.bounded
#print axioms Erdos41.GapSchurDetection.infinite
