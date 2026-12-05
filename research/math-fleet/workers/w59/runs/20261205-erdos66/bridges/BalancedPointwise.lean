import BalancedShiftMerge

/-! Every off-diagonal pair from the overlap injects into a same-colour row outside the overlap. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates.BaseFour.Balanced

private abbrev overlap := pairSums evenShifts oddShifts

private theorem even_carrier {x : ℕ} (hx : x∈evenShifts) : x∈U := by
  obtain ⟨i,rfl⟩ := hx
  exact power_thin (i^2)

private theorem odd_carrier {x : ℕ} (hx : x∈oddShifts) : x∈V := by
  obtain ⟨i,rfl⟩ := hx
  exact ⟨4^(i^2),power_thin (i^2),rfl⟩

private theorem coords_exist (n : ℕ) : ∃ p : ℕ×ℕ, p.1∈U ∧ p.2∈V ∧ p.1+p.2=n := by
  obtain ⟨a,ha,b,hb,hs⟩ := cover n
  exact ⟨(a,b),ha,hb,hs⟩

private noncomputable def coords (n : ℕ) : ℕ×ℕ := Classical.choose (coords_exist n)

private theorem coords_spec (n : ℕ) : (coords n).1∈U ∧ (coords n).2∈V ∧
    (coords n).1+(coords n).2=n := Classical.choose_spec (coords_exist n)

private theorem coords_add {u v : ℕ} (hu : u∈U) (hv : v∈V) :
    coords (u+v) = (u,v) := by
  obtain ⟨ha,hb,hs⟩ := coords_spec (u+v)
  obtain ⟨h₁,h₂⟩ := direct ha hb hu hv hs
  exact Prod.ext h₁ h₂

private theorem in_x {u v : ℕ} (hu : u∈U) (hv : v∈V) : u+v∈X ↔ v∈oddShifts := by
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    exact (direct ha (odd_carrier hb) hu hv h).2 ▸ hb
  · intro h
    exact ⟨u,hu,v,h,rfl⟩

private theorem in_y {u v : ℕ} (hu : u∈U) (hv : v∈V) : u+v∈Y ↔ u∈evenShifts := by
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    exact (direct (even_carrier hb) ha hu hv (by omega : b+a=u+v)).1 ▸ hb
  · intro h
    exact ⟨v,hv,u,h,by omega⟩

private theorem overlap_digits {x : ℕ} (hx : x∈overlap) :
    (coords x).1∈evenShifts ∧ (coords x).2∈oddShifts := by
  obtain ⟨e,he,d,hd,hs⟩ := hx
  rw [← hs,coords_add (even_carrier he) (odd_carrier hd)]
  exact ⟨he,hd⟩

private noncomputable def ev (p : ℕ×ℕ) : ℕ×ℕ := ((coords p.1).1,(coords p.2).1)
private noncomputable def od (p : ℕ×ℕ) : ℕ×ℕ := ((coords p.1).2,(coords p.2).2)
private def assemble (e d : ℕ×ℕ) : ℕ×ℕ := (e.1+d.1,e.2+d.2)

private theorem coordinates (e d : ℕ×ℕ) (he₁ : e.1∈U) (he₂ : e.2∈U)
    (hd₁ : d.1∈V) (hd₂ : d.2∈V) :
    ev (assemble e d) = e ∧ od (assemble e d) = d := by
  rcases e with ⟨a,b⟩
  rcases d with ⟨c,d⟩
  constructor
  · change ((coords (a+c)).1,(coords (b+d)).1)=(a,b)
    rw [coords_add he₁ hd₁,coords_add he₂ hd₂]
  · change ((coords (a+c)).2,(coords (b+d)).2)=(c,d)
    rw [coords_add he₁ hd₁,coords_add he₂ hd₂]

private theorem reassemble (p : ℕ×ℕ) :
    (ev p).1+(od p).1=p.1 ∧ (ev p).2+(od p).2=p.2 :=
  ⟨(coords_spec p.1).2.2,(coords_spec p.2).2.2⟩

private theorem determined {p q : ℕ×ℕ} (he : ev p=ev q) (hd : od p=od q) : p=q := by
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  have h₃ := congrArg Prod.fst hd
  have h₄ := congrArg Prod.snd hd
  obtain ⟨hp₁,hp₂⟩ := reassemble p
  obtain ⟨hq₁,hq₂⟩ := reassemble q
  exact Prod.ext (by omega) (by omega)

private theorem digits {p : ℕ×ℕ} (ha : p.1∈overlap) (hb : p.2∈overlap) :
    ((ev p).1∈evenShifts ∧ (ev p).2∈evenShifts) ∧
      ((od p).1∈oddShifts ∧ (od p).2∈oddShifts) :=
  ⟨⟨(overlap_digits ha).1,(overlap_digits hb).1⟩,
   ⟨(overlap_digits ha).2,(overlap_digits hb).2⟩⟩

private inductive Encoded (p q : ℕ×ℕ) : Prop where
  | even (distinct : (ev p).1≠(ev p).2)
      (moved : ev q=mergeTwo (ev p).1 (ev p).2) (kept : od q=od p)
      (left : q.1∈X \ Y) (right : q.2∈X \ Y) : Encoded p q
  | odd (distinct : (od p).1≠(od p).2)
      (kept : ev q=ev p) (moved : od q=mergeTwo (od p).1 (od p).2)
      (left : q.1∈Y \ X) (right : q.2∈Y \ X) : Encoded p q

private theorem encode {p : ℕ×ℕ} (ha : p.1∈overlap) (hb : p.2∈overlap) (hne : p.1≠p.2) :
    ∃ q : ℕ×ℕ, Encoded p q ∧ q.1+q.2=p.1+p.2 := by
  obtain ⟨⟨he₁,he₂⟩,hd₁,hd₂⟩ := digits ha hb
  obtain ⟨hs₁,hs₂⟩ := reassemble p
  by_cases h : (od p).1=(od p).2
  · have hne' : (ev p).1≠(ev p).2 := by omega
    let e := mergeTwo (ev p).1 (ev p).2
    have hm : e.1∈U \ evenShifts ∧ e.2∈U \ evenShifts := even_mergeable.output he₁ he₂ hne'
    obtain ⟨h₁,h₂⟩ := coordinates e (od p) hm.1.1 hm.2.1 (odd_carrier hd₁) (odd_carrier hd₂)
    refine ⟨assemble e (od p), .even hne' h₁ h₂ ?_ ?_, ?_⟩
    · exact ⟨(in_x hm.1.1 (odd_carrier hd₁)).mpr hd₁,
        fun hy => hm.1.2 ((in_y hm.1.1 (odd_carrier hd₁)).mp hy)⟩
    · exact ⟨(in_x hm.2.1 (odd_carrier hd₂)).mpr hd₂,
        fun hy => hm.2.2 ((in_y hm.2.1 (odd_carrier hd₂)).mp hy)⟩
    · have ht : e.1+e.2=(ev p).1+(ev p).2 := mergeTwo_sum _ _
      change e.1+(od p).1+(e.2+(od p).2)=p.1+p.2
      omega
  · let d := mergeTwo (od p).1 (od p).2
    have hm : d.1∈V \ oddShifts ∧ d.2∈V \ oddShifts := odd_mergeable.output hd₁ hd₂ h
    obtain ⟨h₁,h₂⟩ := coordinates (ev p) d (even_carrier he₁) (even_carrier he₂) hm.1.1 hm.2.1
    refine ⟨assemble (ev p) d, .odd h h₁ h₂ ?_ ?_, ?_⟩
    · exact ⟨(in_y (even_carrier he₁) hm.1.1).mpr he₁,
        fun hx => hm.1.2 ((in_x (even_carrier he₁) hm.1.1).mp hx)⟩
    · exact ⟨(in_y (even_carrier he₂) hm.2.1).mpr he₂,
        fun hx => hm.2.2 ((in_x (even_carrier he₂) hm.2.1).mp hx)⟩
    · have ht : d.1+d.2=(od p).1+(od p).2 := mergeTwo_sum _ _
      change (ev p).1+d.1+((ev p).2+d.2)=p.1+p.2
      omega

private theorem recover {p r q : ℕ×ℕ} (hp₁ : p.1∈overlap) (hp₂ : p.2∈overlap)
    (hr₁ : r.1∈overlap) (hr₂ : r.2∈overlap) (hp : Encoded p q) (hr : Encoded r q) : p=r := by
  obtain ⟨⟨a,b⟩,c,d⟩ := digits hp₁ hp₂
  obtain ⟨⟨a',b'⟩,c',d'⟩ := digits hr₁ hr₂
  cases hp with
  | even ne e o hx _ =>
    cases hr with
    | even ne' e' o' _ _ =>
      obtain ⟨h₁,h₂⟩ := even_mergeable.recover a b a' b' ne ne' (e.symm.trans e')
      exact determined (Prod.ext h₁ h₂) (o.symm.trans o')
    | odd _ _ _ hy _ => exact (hx.2 hy.1).elim
  | odd ne e o hy _ =>
    cases hr with
    | even _ _ _ hx _ => exact (hy.2 hx.1).elim
    | odd ne' e' o' _ _ =>
      obtain ⟨h₁,h₂⟩ := odd_mergeable.recover c d c' d' ne ne' (o.symm.trans o')
      exact determined (e.symm.trans e') (Prod.ext h₁ h₂)

private noncomputable def pairs (B : Set ℕ) (n : ℕ) : Finset (ℕ×ℕ) := by
  classical
  exact (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1∈B ∧ p.2∈B)

private theorem mem_pairs {B : Set ℕ} {n : ℕ} {p : ℕ×ℕ} :
    p∈pairs B n ↔ p.1+p.2=n ∧ p.1∈B ∧ p.2∈B := by
  classical
  simp only [pairs,Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal]

private theorem pairs_card (B : Set ℕ) (n : ℕ) : (pairs B n).card=sumRep B n := by
  classical
  simp only [pairs,sumRep_def]

/-- Every row reaches the mixed baseline apart from a possible single diagonal overlap pair. -/
theorem pointwise (n : ℕ) :
    2*shiftPairs n ≤ sumRep A n +
      (if ∃ z ∈ pairSums evenShifts oddShifts, z+z=n then 1 else 0) := by
  classical
  let off := (pairs overlap n).filter (fun p => p.1≠p.2)
  let left := pairs (X \ Y) n
  let right := pairs (Y \ X) n
  have send {p : ℕ×ℕ} (hp : p∈off) :
      ∃ q : ℕ×ℕ, Encoded p q ∧ q∈left∪right := by
    obtain ⟨hmem,hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs,ha,hb⟩ := mem_pairs.mp hmem
    obtain ⟨q,hq,hn⟩ := encode ha hb hne
    refine ⟨q,hq,?_⟩
    cases hq with
    | even _ _ _ h₁ h₂ =>
      exact Finset.mem_union_left _ (mem_pairs.mpr ⟨hn.trans hs,h₁,h₂⟩)
    | odd _ _ _ h₁ h₂ =>
      exact Finset.mem_union_right _ (mem_pairs.mpr ⟨hn.trans hs,h₁,h₂⟩)
  let f (p : ℕ×ℕ) : ℕ×ℕ := if h : p∈off then Classical.choose (send h) else (0,0)
  have spec {p : ℕ×ℕ} (hp : p∈off) : Encoded p (f p) ∧ f p∈left∪right := by
    simpa only [f,dif_pos hp] using Classical.choose_spec (send hp)
  have hcard : off.card ≤ left.card+right.card := by
    calc
      off.card ≤ (left∪right).card := by
        apply Finset.card_le_card_of_injOn f
        · intro p hp
          exact (spec hp).2
        · intro p hp r hr he
          obtain ⟨_,hp₁,hp₂⟩ := mem_pairs.mp (Finset.mem_filter.mp hp).1
          obtain ⟨_,hr₁,hr₂⟩ := mem_pairs.mp (Finset.mem_filter.mp hr).1
          exact recover hp₁ hp₂ hr₁ hr₂ (spec hp).1 (he.symm ▸ (spec hr).1)
      _ ≤ _ := Finset.card_union_le left right
  have diag : (pairs overlap n).card ≤ off.card+
      (if ∃ z ∈ overlap, z+z=n then 1 else 0) := by
    split_ifs with h
    · have sub : pairs overlap n ⊆ off ∪ {(n/2,n/2)} := by
        intro p hp
        by_cases he : p.1=p.2
        · apply Finset.mem_union_right
          apply Finset.mem_singleton.mpr
          have hs := (mem_pairs.mp hp).1
          exact Prod.ext (by change p.1=n/2; omega) (by change p.2=n/2; omega)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,he⟩)
      calc
        _ ≤ (off ∪ {(n/2,n/2)}).card := Finset.card_le_card sub
        _ ≤ off.card + ({(n/2,n/2)} : Finset (ℕ×ℕ)).card := Finset.card_union_le _ _
        _ = _ := by rw [Finset.card_singleton]
    · have sub : pairs overlap n ⊆ off := by
        intro p hp
        obtain ⟨hs,ha,_⟩ := mem_pairs.mp hp
        exact Finset.mem_filter.mpr ⟨hp,fun he => h ⟨p.1,ha,by omega⟩⟩
      simpa only [Nat.add_zero] using Finset.card_le_card sub
  change off.card ≤ (pairs (X \ Y) n).card+(pairs (Y \ X) n).card at hcard
  simp only [pairs_card] at hcard diag
  have identity := union_row n
  change sumRep A n+sumRep overlap n=2*shiftPairs n+sumRep (X \ Y) n+sumRep (Y \ X) n at identity
  change 2*shiftPairs n ≤ sumRep A n + (if ∃ z ∈ overlap, z+z=n then 1 else 0)
  omega

theorem one_unit (n : ℕ) : 2*shiftPairs n ≤ sumRep A n+1 := by
  classical
  have h := pointwise n
  split_ifs at h <;> omega

end Erdos66Certificates.BaseFour.Balanced

#print axioms Erdos66Certificates.BaseFour.Balanced.pointwise
#print axioms Erdos66Certificates.BaseFour.Balanced.one_unit
