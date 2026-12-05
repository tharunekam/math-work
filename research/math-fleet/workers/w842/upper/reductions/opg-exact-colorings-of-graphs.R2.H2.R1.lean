import OMAReductions.R_opg_exact_colorings_of_graphs_R2

-- Credit: @tharunekam

/-!
# Small avoided palettes in the upper range of Erickson's conjecture

We eliminate every pair with 10 < c and 3 ≤ m ≤ 6. A finite list of
integer anchors realizes every prescribed number k ≥ 5 of internal colors,
with the color of an edge given by the sum of its endpoint positions.
Three anchors give three different sums. Four ordered anchors give at least
five. The resulting internal palette never has size two or four. Giving
each anchor-to-tail edge one shared color shifts both omissions by one.

@ordinarybob previously established all four avoided palette sizes and the
shared-marker lift in the public problem discussion (note 1154061 and its
follow-up). This formalization uses ordered integer sums. The finite
marked-graph equivalence is from the canonical parent reduction. Ranđelović
studies the corresponding infinite families in arXiv:2512.04233.

For m ≥ 7 the two hypotheses distinguish the interval
2m < c ≤ 5m/2 from the range above 5m/2. The former admits an explicit
finite triangle and marked-graph certificate after a prime sieve.
-/

open scoped Sym2
open Finset

namespace EricksonUpper.Anchors

/-- Convert a finite anchor coloring that never sees exactly d internal colors
into an infinite example. The shift b specifies whether the edges from an
anchor to the infinite tail have a separate shared color. -/
theorem avoid_from_anchors {n k d b : Nat} (budget : n≤2*(k+b+1)) (nb : 0<n)
    (shift : b≤1) (pos : 0<d) (shade : Fin n → Fin n → Fin k)
    (sym : ∀ i j, shade i j=shade j i)
    (onto : ∀ z, ∃ i j, i≠j ∧ shade i j=z)
    (avoid : ∀ (A : Fin n → Prop) (S : Finset (Fin k)),
      (∀ z, z∈S ↔ ∃ i, A i ∧ ∃ j, A j ∧ i≠j ∧ shade i j=z) → S.card≠d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P (k+b+1) (d+b+1) := by
  classical
  let base : Fin (k+b+1) := ⟨0,by omega⟩
  let mark : Fin (k+b+1) := ⟨b,by omega⟩
  let lift (z : Fin k) : Fin (k+b+1) := ⟨z.val+b+1,by have := z.isLt; omega⟩
  have inj : Function.Injective lift := by
    intro x y h
    have h' := congrArg Fin.val h
    apply Fin.ext
    change x.val+b+1=y.val+b+1 at h'
    omega
  let edge : Option (Fin n) → Option (Fin n) → Fin (k+b+1)
    | none, none => base
    | some _, none => mark
    | none, some _ => mark
    | some i, some j => lift (shade i j)
  have edgeSym (i j) : edge i j=edge j i := by
    cases i <;> cases j <;> simp [edge,sym]
  let code : Sym2 (Option (Fin n)) → Fin (k+b+1) := Sym2.lift ⟨edge,edgeSym⟩
  let pal (U : Finset (Option (Fin n))) := insert base
    (((U ×ˢ U).filter fun p => p.1≠p.2).image fun p => edge p.1 p.2)
  have pm (U : Finset (Option (Fin n))) (z : Fin (k+b+1)) :
      z∈pal U ↔ z=base ∨ ∃ u∈U, ∃ v∈U, u≠v ∧ edge u v=z := by
    simp only [pal,mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
    aesop
  let core (U : Finset (Option (Fin n))) := (univ : Finset (Fin k)).filter
    (fun z => ∃ i, some i∈U ∧ ∃ j, some j∈U ∧ i≠j ∧ shade i j=z)
  have cm (U : Finset (Option (Fin n))) (z : Fin k) :
      z∈core U ↔ ∃ i, some i∈U ∧ ∃ j, some j∈U ∧ i≠j ∧ shade i j=z := by
    simp only [core,mem_filter,mem_univ,true_and]
  let extra : Finset (Fin (k+b+1)) := {base,mark}
  have esize : extra.card=b+1 := by
    by_cases zero : b=0
    · have e : mark=base := by apply Fin.ext; exact zero
      simp [extra,e,zero]
    · have ne : base≠mark := by
        intro eq
        exact zero (congrArg Fin.val eq).symm
      rw [show extra.card=2 from Finset.card_pair ne]
      omega
  have pd (U : Finset (Option (Fin n))) : Disjoint extra ((core U).image lift) := by
    apply Finset.disjoint_left.mpr
    intro z ez iz
    obtain ⟨v,_,rfl⟩ := mem_image.mp iz
    have cases : lift v=base ∨ lift v=mark := by simpa only [extra,mem_insert,mem_singleton] using ez
    rcases cases with eq | eq <;> have hi := congrArg Fin.val eq
    · change v.val+b+1=0 at hi
      omega
    · change v.val+b+1=b at hi
      omega
  have palette (U : Finset (Option (Fin n))) (hn : none∈U) (i : Fin n) (hi : some i∈U) :
      pal U=extra ∪ (core U).image lift := by
    ext z
    rw [pm,mem_union,mem_image]
    change _ ↔ (z∈({base,mark} : Finset _) ∨ ∃ v∈core U, lift v=z)
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro (rfl | ⟨u,hu,v,hv,uv,rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · cases u with
        | none =>
          cases v with
          | none => exact (uv rfl).elim
          | some t => exact Or.inl (Or.inr rfl)
        | some a =>
          cases v with
          | none => exact Or.inl (Or.inr rfl)
          | some t =>
            exact Or.inr ⟨shade a t,(cm U _).mpr ⟨a,hu,t,hv,fun eq => uv (congrArg some eq),rfl⟩,rfl⟩
    · rintro ((rfl | rfl) | ⟨v,hv,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨none,hn,some i,hi,by simp,rfl⟩
      · obtain ⟨a,ha,t,ht,ne,rfl⟩ := (cm U _).mp hv
        exact Or.inr ⟨some a,ha,some t,ht,fun eq => ne (Option.some.inj eq),rfl⟩
  apply OMA.R_opg_exact_colorings_of_graphs_R2.avoid_iff_finite.mpr
  refine ⟨n,budget,code,?_,?_⟩
  · change pal univ=univ
    let i : Fin n := ⟨0,nb⟩
    rw [palette univ (mem_univ _) i (mem_univ _)]
    apply Finset.eq_univ_of_forall
    intro z
    by_cases small : z.val≤b
    · apply mem_union.mpr
      left
      have dis : z.val=0 ∨ z.val=b := by omega
      rcases dis with e | e
      · exact mem_insert.mpr (Or.inl (Fin.ext e))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Fin.ext e)))
    · let v : Fin k := ⟨z.val-(b+1),by have := z.isLt; omega⟩
      obtain ⟨a,t,ne,eq⟩ := onto v
      apply mem_union.mpr
      right
      apply mem_image.mpr
      refine ⟨v,(cm univ _).mpr ⟨a,mem_univ _,t,mem_univ _,ne,eq⟩,?_⟩
      apply Fin.ext
      change z.val-(b+1)+b+1=z.val
      omega
  · intro U hn
    change (pal U).card ≠ d+b+1
    by_cases live : ∃ i, some i∈U
    · obtain ⟨i,hi⟩ := live
      rw [palette U hn i hi, Finset.card_union_of_disjoint (pd U),esize,card_image_of_injective _ inj]
      have bound := avoid (fun a => some a∈U) (core U) (cm U)
      omega
    · have singleton : pal U={base} := by
        ext z
        rw [pm,mem_singleton]
        refine ⟨?_,Or.inl⟩
        rintro (e | ⟨u,hu,v,hv,ne,_⟩)
        · exact e
        · cases u with
          | some a => exact (live ⟨a,hu⟩).elim
          | none =>
            cases v with
            | none => exact (ne rfl).elim
            | some a => exact (live ⟨a,hv⟩).elim
      rw [singleton,card_singleton]
      omega

end EricksonUpper.Anchors

namespace EricksonOrderedSums

/-- Moving only the final anchor one unit to the right gives the even totals.
Every integer between the endpoint sums is attained by a distinct pair. -/
theorem interval_anchors {n extra : Nat} (hn : 3 ≤ n) (he : extra ≤ 1) :
    let x := fun i : Nat => if i = n then n+extra else i
    (∀ i j, i<j → j≤n → x i < x j) ∧
    (∀ i j, i<j → j≤n → 1 ≤ x i + x j ∧ x i + x j ≤ 2*n-1+extra) ∧
    (∀ s, 1 ≤ s → s ≤ 2*n-1+extra →
      ∃ i j : Nat, i<j ∧ j≤n ∧ x i+x j=s) := by
  let x := fun i : Nat => if i=n then n+extra else i
  change (∀ i j, i<j → j≤n → x i < x j) ∧
    (∀ i j, i<j → j≤n → 1 ≤ x i + x j ∧ x i + x j ≤ 2*n-1+extra) ∧
    (∀ s, 1 ≤ s → s ≤ 2*n-1+extra → ∃ i j : Nat, i<j ∧ j≤n ∧ x i+x j=s)
  have before {i : Nat} (h : i<n) : x i=i := by simp [x, Nat.ne_of_lt h]
  have last : x n=n+extra := by simp [x]
  have bounds {j : Nat} (hj : j≤n) : j ≤ x j ∧ x j ≤ n+extra := by
    by_cases eq : j=n
    · subst j; rw [last]; omega
    · rw [before (by omega)]; omega
  constructor
  · intro i j lt top
    rw [before (by omega)]
    exact Nat.lt_of_lt_of_le lt (bounds top).1
  constructor
  · intro i j lt top
    rw [before (by omega)]
    have := bounds top
    omega
  · intro s lo hi
    by_cases small : s<n
    · refine ⟨0,s,by omega,by omega,?_⟩
      rw [before (by omega : 0<n),before small,Nat.zero_add]
    by_cases eq : s=n
    · subst s
      refine ⟨1,n-1,by omega,by omega,?_⟩
      rw [before (by omega : 1<n),before (by omega : n-1<n)]
      omega
    refine ⟨s-(n+extra),n,by omega,Nat.le_refl _,?_⟩
    rw [before (by omega : s-(n+extra)<n),last]
    omega

/-- Every palette of at least five colors occurs as the exact ordered
pair sums of a strictly increasing list of at most k anchors. -/
theorem realize (k : Nat) (hk : 5 ≤ k) :
    ∃ n : Nat, 3≤n ∧ n+1≤k ∧ ∃ x : Nat → Nat,
      (∀ i j, i<j → j≤n → x i < x j) ∧
      (∀ i j, i<j → j≤n → 1 ≤ x i+x j ∧ x i+x j ≤ k) ∧
      (∀ s, 1≤s → s≤k → ∃ i j : Nat, i<j ∧ j≤n ∧ x i+x j=s) := by
  let n := (k+1)/2
  let extra := (k+1)%2
  have hn : 3≤n := by dsimp [n]; omega
  have he : extra≤1 := by dsimp [extra]; omega
  have top : 2*n-1+extra=k := by dsimp [n,extra]; omega
  refine ⟨n,hn,by dsimp [n]; omega,fun i => if i=n then n+extra else i,?_⟩
  simpa only [top] using interval_anchors hn he

/-- Four ordered points produce five different pair sums. -/
theorem five_of_four {a b c d : Nat} (ab : a<b) (bc : b<c) (cd : c<d) :
    a+b < a+c ∧ a+c < a+d ∧ a+d < b+d ∧ b+d < c+d := by omega

/-- All three pair sums on a triangle are different. -/
theorem three_of_three {a b c : Nat} (ab : a<b) (bc : b<c) :
    a+b < a+c ∧ a+c < b+c := by omega

end EricksonOrderedSums

namespace EricksonOrderedSums

/-- Give the anchors symmetric colors in Fin k. On a distinct pair the
one-based color is exactly the sum of its two anchor positions. -/
theorem shade_realizes (k : Nat) (hk : 5 ≤ k) :
    ∃ N : Nat, 0<N ∧ N≤k ∧ ∃ (x : Fin N → Nat) (shade : Fin N → Fin N → Fin k),
      (∀ i j, i<j → x i<x j) ∧ (∀ i j, shade i j=shade j i) ∧
      (∀ z, ∃ i j, i≠j ∧ shade i j=z) ∧
      (∀ i j, i≠j → (shade i j).val+1=x i+x j) := by
  obtain ⟨n,hn,nk,x,inc,bounded,onto⟩ := realize k hk
  let shade (i j : Fin (n+1)) : Fin k :=
    ⟨(x i.val+x j.val-1)%k,Nat.mod_lt _ (by omega)⟩
  have label (i j : Fin (n+1)) (ne : i≠j) : (shade i j).val+1=x i.val+x j.val := by
    have diff : i.val≠j.val := fun eq => ne (Fin.ext eq)
    have limits : 1≤x i.val+x j.val ∧ x i.val+x j.val≤k := by
      by_cases less : i.val<j.val
      · exact bounded _ _ less (by have := j.isLt; omega)
      · have other := bounded j.val i.val (by omega) (by have := i.isLt; omega)
        rwa [Nat.add_comm (x j.val) (x i.val)] at other
    change (x i.val+x j.val-1)%k+1=x i.val+x j.val
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨n+1,by omega,nk,fun i => x i.val,shade,?_,?_,?_,label⟩
  · intro i j lt
    exact inc _ _ lt (by have := j.isLt; omega)
  · intro i j
    apply Fin.ext
    change (x i.val+x j.val-1)%k=(x j.val+x i.val-1)%k
    rw [Nat.add_comm (x i.val) (x j.val)]
  · intro z
    obtain ⟨a,b,lt,top,hit⟩ := onto (z.val+1) (by omega) (by have := z.isLt; omega)
    let i : Fin (n+1) := ⟨a,by omega⟩
    let j : Fin (n+1) := ⟨b,by omega⟩
    have ne : i≠j := by
      intro eq
      have bad := congrArg Fin.val eq
      change a=b at bad
      omega
    refine ⟨i,j,ne,Fin.ext ?_⟩
    have h := label i j ne
    change (shade i j).val+1=x a+x b at h
    omega

end EricksonOrderedSums

/-! The small-parameter range was previously verified by @ordinarybob. The following lemmas use ordered anchor sums for the two forbidden palette sizes. -/
namespace EricksonOrderedSums

open Finset

private lemma ordered_lower3 {k : Nat} (S : Finset (Fin k)) (z0 z1 z2 : Fin k)
    (m0 : z0 ∈ S) (m1 : z1 ∈ S) (m2 : z2 ∈ S)
    (t0 : z0 < z1) (t1 : z1 < z2) : 3 ≤ S.card := by
  let r : ↥S ≃o Fin S.card := (S.orderIsoOfFin rfl).symm
  have v0 : (r ⟨z0,m0⟩).val < (r ⟨z1,m1⟩).val :=
    r.strictMono (show (⟨z0,m0⟩ : ↥S) < ⟨z1,m1⟩ from t0)
  have v1 : (r ⟨z1,m1⟩).val < (r ⟨z2,m2⟩).val :=
    r.strictMono (show (⟨z1,m1⟩ : ↥S) < ⟨z2,m2⟩ from t1)
  have top := (r ⟨z2,m2⟩).isLt
  omega

private lemma ordered_lower5 {k : Nat} (S : Finset (Fin k)) (z0 z1 z2 z3 z4 : Fin k)
    (m0 : z0 ∈ S) (m1 : z1 ∈ S) (m2 : z2 ∈ S) (m3 : z3 ∈ S) (m4 : z4 ∈ S)
    (t0 : z0 < z1) (t1 : z1 < z2) (t2 : z2 < z3) (t3 : z3 < z4) : 5 ≤ S.card := by
  let r : ↥S ≃o Fin S.card := (S.orderIsoOfFin rfl).symm
  have v0 : (r ⟨z0,m0⟩).val < (r ⟨z1,m1⟩).val :=
    r.strictMono (show (⟨z0,m0⟩ : ↥S) < ⟨z1,m1⟩ from t0)
  have v1 : (r ⟨z1,m1⟩).val < (r ⟨z2,m2⟩).val :=
    r.strictMono (show (⟨z1,m1⟩ : ↥S) < ⟨z2,m2⟩ from t1)
  have v2 : (r ⟨z2,m2⟩).val < (r ⟨z3,m3⟩).val :=
    r.strictMono (show (⟨z2,m2⟩ : ↥S) < ⟨z3,m3⟩ from t2)
  have v3 : (r ⟨z3,m3⟩).val < (r ⟨z4,m4⟩).val :=
    r.strictMono (show (⟨z3,m3⟩ : ↥S) < ⟨z4,m4⟩ from t3)
  have top := (r ⟨z4,m4⟩).isLt
  omega

private lemma ordered_shades3 {n k : Nat} (x : Fin n → Nat)
    (increasing : ∀ i j, i<j → x i < x j) (shade : Fin n → Fin n → Fin k)
    (value : ∀ i j, i≠j → (shade i j).val+1 = x i+x j)
    (T : Finset (Fin n)) (S : Finset (Fin k))
    (realized : ∀ i ∈ T, ∀ j ∈ T, i≠j → shade i j ∈ S)
    (enough : 3 ≤ T.card) : 3 ≤ S.card := by
  let e : Fin 3 ↪o Fin n := T.orderEmbOfCardLe enough
  have h0 : e 0 ∈ T := T.orderEmbOfCardLe_mem enough 0
  have h1 : e 1 ∈ T := T.orderEmbOfCardLe_mem enough 1
  have h2 : e 2 ∈ T := T.orderEmbOfCardLe_mem enough 2
  have step0 : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 3) < 1)
  have x0 := increasing _ _ step0
  have step1 : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 3) < 2)
  have x1 := increasing _ _ step1
  have diff01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  have col01 := value _ _ diff01
  have diff02 : e 0 ≠ e 2 := e.injective.ne (by decide)
  have col02 := value _ _ diff02
  have diff12 : e 1 ≠ e 2 := e.injective.ne (by decide)
  have col12 := value _ _ diff12
  apply ordered_lower3 S (shade (e 0) (e 1)) (shade (e 0) (e 2)) (shade (e 1) (e 2))
  · exact realized _ h0 _ h1 diff01
  · exact realized _ h0 _ h2 diff02
  · exact realized _ h1 _ h2 diff12
  · change (shade (e 0) (e 1)).val < (shade (e 0) (e 2)).val
    omega
  · change (shade (e 0) (e 2)).val < (shade (e 1) (e 2)).val
    omega

private lemma ordered_shades4 {n k : Nat} (x : Fin n → Nat)
    (increasing : ∀ i j, i<j → x i < x j) (shade : Fin n → Fin n → Fin k)
    (value : ∀ i j, i≠j → (shade i j).val+1 = x i+x j)
    (T : Finset (Fin n)) (S : Finset (Fin k))
    (realized : ∀ i ∈ T, ∀ j ∈ T, i≠j → shade i j ∈ S)
    (enough : 4 ≤ T.card) : 5 ≤ S.card := by
  let e : Fin 4 ↪o Fin n := T.orderEmbOfCardLe enough
  have h0 : e 0 ∈ T := T.orderEmbOfCardLe_mem enough 0
  have h1 : e 1 ∈ T := T.orderEmbOfCardLe_mem enough 1
  have h2 : e 2 ∈ T := T.orderEmbOfCardLe_mem enough 2
  have h3 : e 3 ∈ T := T.orderEmbOfCardLe_mem enough 3
  have step0 : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 4) < 1)
  have x0 := increasing _ _ step0
  have step1 : e 1 < e 2 := e.strictMono (by decide : (1 : Fin 4) < 2)
  have x1 := increasing _ _ step1
  have step2 : e 2 < e 3 := e.strictMono (by decide : (2 : Fin 4) < 3)
  have x2 := increasing _ _ step2
  have diff01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  have col01 := value _ _ diff01
  have diff02 : e 0 ≠ e 2 := e.injective.ne (by decide)
  have col02 := value _ _ diff02
  have diff03 : e 0 ≠ e 3 := e.injective.ne (by decide)
  have col03 := value _ _ diff03
  have diff13 : e 1 ≠ e 3 := e.injective.ne (by decide)
  have col13 := value _ _ diff13
  have diff23 : e 2 ≠ e 3 := e.injective.ne (by decide)
  have col23 := value _ _ diff23
  apply ordered_lower5 S (shade (e 0) (e 1)) (shade (e 0) (e 2)) (shade (e 0) (e 3)) (shade (e 1) (e 3)) (shade (e 2) (e 3))
  · exact realized _ h0 _ h1 diff01
  · exact realized _ h0 _ h2 diff02
  · exact realized _ h0 _ h3 diff03
  · exact realized _ h1 _ h3 diff13
  · exact realized _ h2 _ h3 diff23
  · change (shade (e 0) (e 1)).val < (shade (e 0) (e 2)).val
    omega
  · change (shade (e 0) (e 2)).val < (shade (e 0) (e 3)).val
    omega
  · change (shade (e 0) (e 3)).val < (shade (e 1) (e 3)).val
    omega
  · change (shade (e 1) (e 3)).val < (shade (e 2) (e 3)).val
    omega

lemma palette_two_four {n k : Nat} (x : Fin n → Nat)
    (increasing : ∀ i j, i<j → x i < x j) (shade : Fin n → Fin n → Fin k)
    (sym : ∀ i j, shade i j = shade j i)
    (value : ∀ i j, i≠j → (shade i j).val+1 = x i+x j)
    (A : Fin n → Prop) (S : Finset (Fin k))
    (hS : ∀ z, z ∈ S ↔ ∃ i, A i ∧ ∃ j, A j ∧ i≠j ∧ shade i j=z) :
    S.card ≠ 2 ∧ S.card ≠ 4 := by
  classical
  let T := Finset.univ.filter A
  have mem (i : Fin n) : i ∈ T ↔ A i := by simp [T]
  have shows : ∀ i ∈ T, ∀ j ∈ T, i≠j → shade i j ∈ S := by
    intro i hi j hj hn
    exact (hS _).mpr ⟨i,(mem _).mp hi,j,(mem _).mp hj,hn,rfl⟩
  let ordered := (T ×ˢ T).filter fun ij => ij.1 < ij.2
  have incl : S ⊆ ordered.image (fun ij => shade ij.1 ij.2) := by
    intro z hz
    obtain ⟨i,hi,j,hj,ne,e⟩ := (hS z).mp hz
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(mem _).mpr hi,(mem _).mpr hj⟩,lt⟩,e⟩
    · exact Finset.mem_image.mpr ⟨(j,i),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(mem _).mpr hj,(mem _).mpr hi⟩,gt⟩,(sym j i).trans e⟩
  have upper : S.card ≤ T.card.choose 2 := calc
    S.card ≤ (ordered.image (fun ij => shade ij.1 ij.2)).card := Finset.card_le_card incl
    _ ≤ ordered.card := Finset.card_image_le
    _ = T.card.choose 2 := Finset.card_product_filter_lt (s:=T)
  constructor
  · intro bad
    by_cases enough : 3 ≤ T.card
    · have := ordered_shades3 x increasing shade value T S shows enough
      omega
    · have top := Nat.choose_le_choose 2 (show T.card ≤ 2 by omega)
      change T.card.choose 2 ≤ 1 at top
      omega
  · intro bad
    by_cases enough : 4 ≤ T.card
    · have := ordered_shades4 x increasing shade value T S shows enough
      omega
    · have top := Nat.choose_le_choose 2 (show T.card ≤ 3 by omega)
      change T.card.choose 2 ≤ 3 at top
      omega

end EricksonOrderedSums

namespace EricksonUpper.Anchors

/-- A finite anchor-palette spectrum missing 2 and 4 yields both choices of
shared marking. @ordinarybob gave these shifts with a different anchor core. -/
theorem ordered_lift (k b d : Nat) (hk : 5≤k) (hb : b≤1) (hd : d=2 ∨ d=4) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P (k+b+1) (d+b+1) := by
  classical
  obtain ⟨N,pos,bound,x,shade,inc,sym,onto,v⟩ := EricksonOrderedSums.shade_realizes k hk
  apply avoid_from_anchors (n:=N) (k:=k) (d:=d) (b:=b) (by omega) pos hb (by omega)
    shade sym onto
  intro A S mem
  have h := EricksonOrderedSums.palette_two_four x inc shade sym v A S mem
  rcases hd with rfl | rfl
  · exact h.1
  · exact h.2

/-- With at least seven colors all four forbidden sizes follow from ordered sums. -/
theorem avoid_small {c m : Nat} (hc : 7≤c) (low : 3≤m) (high : m≤6) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  have plain : c-1+0+1=c := by omega
  have marked : c-2+1+1=c := by omega
  have cases : m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · simpa only [plain] using ordered_lift (c-1) 0 2 (by omega) (by decide) (by decide)
  · simpa only [marked] using ordered_lift (c-2) 1 2 (by omega) (by decide) (by decide)
  · simpa only [plain] using ordered_lift (c-1) 0 4 (by omega) (by decide) (by decide)
  · simpa only [marked] using ordered_lift (c-2) 1 4 (by omega) (by decide) (by decide)

end EricksonUpper.Anchors

namespace OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1

open OMA.S_opg_exact_colorings_of_graphs

/-- Avoidance on the first interval above the doubled avoided palette. -/
def H1 : Prop := ∀ c m : Nat, 10 < c → 7 ≤ m → 2*m < c →
  2*c ≤ 5*m → ¬ P c m

/-- Avoidance above the five-halves range. -/
def H2 : Prop := ∀ c m : Nat, 10 < c → 7 ≤ m → 5*m < 2*c → ¬ P c m

theorem main : H1 → H2 → OMA.R_opg_exact_colorings_of_graphs_R2.H2 := by
  intro adjacent far c m bound three above
  apply OMA.R_opg_exact_colorings_of_graphs_R2.avoid_iff_finite.mp
  by_cases small : m ≤ 6
  · exact EricksonUpper.Anchors.avoid_small (by omega) three small
  by_cases narrow : 2*c ≤ 5*m
  · exact adjacent c m bound (by omega) above narrow
  · exact far c m bound (by omega) (by omega)

end OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1
