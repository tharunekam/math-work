import Pattern

namespace EricksonXor

/-- Exact palette cardinalities of all 256 subsets of an eight-point XOR cube.
A nonzero color z occurs precisely when the subset contains both i and i XOR z. -/
theorem mask_spectrum (mask : Nat) (small : mask<256) :
    let t := ((List.range 8).filter (fun i => mask.testBit i)).length
    let z := ((List.range 7).filter (fun j => (List.range 8).any fun i =>
      mask.testBit i && mask.testBit (i ^^^ (j+1)))).length
    (t,z) ∈ [(0,0),(1,0),(2,1),(3,3),(4,3),(4,6),(5,7),(6,7),(7,7),(8,7)] := by
  let t (m : Nat) := ((List.range 8).filter (fun i => m.testBit i)).length
  let z (m : Nat) := ((List.range 7).filter (fun j => (List.range 8).any fun i =>
    m.testBit i && m.testBit (i ^^^ (j+1)))).length
  let vals : List (Nat × Nat) := [(0,0),(1,0),(2,1),(3,3),(4,3),(4,6),(5,7),(6,7),(7,7),(8,7)]
  let good (m : Nat) := decide ((t m,z m)∈vals)
  change (t mask,z mask)∈vals
  have all : (List.range 256).all good=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all mask (List.mem_range.mpr small))

theorem deficit_of_spectrum {t z : Nat}
    (h : (t,z) ∈ [(0,0),(1,0),(2,1),(3,3),(4,3),(4,6),(5,7),(6,7),(7,7),(8,7)]) :
    ∃ a b e d : Nat, t*(t-1)/2=z+3*a+8*b+14*e+21*d ∧ 4*a+6*b+7*e+8*d≤t := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨1,0,0,0,by decide⟩
  · exact ⟨0,0,0,0,by decide⟩
  · exact ⟨1,0,0,0,by decide⟩
  · exact ⟨0,1,0,0,by decide⟩
  · exact ⟨0,0,1,0,by decide⟩
  · exact ⟨0,0,0,1,by decide⟩

end EricksonXor

namespace EricksonXor

/-- Encode an arbitrary subset of the eight numeric labels as one mask. -/
theorem encode8 (p : Fin 8 → Bool) : ∃ m < 256, ∀ i : Fin 8, m.testBit i.val=p i := by
  let digits (a b c d e f g h : Bool) := [a,b,c,d,e,f,g,h]
  let encode (a b c d e f g h : Bool) := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+
    16*e.toNat+32*f.toNat+64*g.toNat+128*h.toNat
  have checked : ∀ a b c d e f g h : Bool,
      encode a b c d e f g h<256 ∧ ∀ i : Fin 8,
        (encode a b c d e f g h).testBit i.val=(digits a b c d e f g h)[i.val]! := by
    decide +kernel
  have s := checked (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)
  refine ⟨_,s.1,fun i => (s.2 i).trans ?_⟩
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => rfl
  | ⟨i+8,h⟩ => omega

/-- XOR stays in the cube, is involutive in its second operand and vanishes
only on a repeated label. -/
theorem xor_small (i j : Nat) (li : i<8) (lj : j<8) :
    (i ^^^ j)<8 ∧ (i ^^^ (i ^^^ j))=j ∧ ((i ^^^ j)=0 ↔ i=j) := by
  have v : ∀ a b : Fin 8, (a.val ^^^ b.val)<8 ∧ (a.val ^^^ (a.val ^^^ b.val))=b.val ∧
      ((a.val ^^^ b.val)=0 ↔ a.val=b.val) := by decide +kernel
  exact v ⟨i,li⟩ ⟨j,lj⟩

theorem prefix_data {n c : Nat}
    (shape : (n=4 ∧ c=3) ∨ (n=6 ∧ c=7) ∨ (n=7 ∧ c=7) ∨ (n=8 ∧ c=7)) :
    n≤8 ∧ c≤7 ∧
    (∀ i j : Fin n, i≠j → 1 ≤ (i.val ^^^ j.val) ∧ (i.val ^^^ j.val) ≤ c) ∧
    (∀ z : Fin c, ∃ i j : Fin n, i≠j ∧ (i.val ^^^ j.val)=z.val+1) := by
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

end EricksonXor

namespace EricksonXor
open Finset

/-- The full spectrum on an arbitrary vertex subset of the three-dimensional XOR cube. -/
theorem cube_spectrum (A C : Finset (Fin 8))
    (hc : ∀ z, z∈C ↔ ∃ i∈A, ∃ j∈A, i≠j ∧ (i.val ^^^ j.val)=z.val) :
    (A.card,C.card) ∈ [(0,0),(1,0),(2,1),(3,3),(4,3),(4,6),(5,7),(6,7),(7,7),(8,7)] := by
  classical
  obtain ⟨m,small,bits⟩ := encode8 (fun i => decide (i∈A))
  have live (i : Fin 8) : m.testBit i.val=true ↔ i∈A := by simp only [bits,decide_eq_true_eq]
  let L := (List.range 8).filter (fun i => m.testBit i)
  let hit (z : Nat) := (List.range 8).any fun i => m.testBit i && m.testBit (i ^^^ z)
  let R := (List.range 7).filter (fun j => hit (j+1))
  have veq : A.image Fin.val = L.toFinset := by
    ext i
    simp only [Finset.mem_image,List.mem_toFinset,L,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.isLt,(live v).mpr hv⟩
    · rintro ⟨lo,bi⟩
      exact ⟨⟨i,lo⟩,(live ⟨i,lo⟩).mp bi,rfl⟩
  have nonzero (z : Fin 8) (hz : z∈C) : 0<z.val := by
    obtain ⟨i,_,j,_,ne,eq⟩ := (hc z).mp hz
    have h := (xor_small _ _ i.isLt j.isLt).2.2
    have nz : i.val≠j.val := fun e => ne (Fin.ext e)
    omega
  have occurs (z : Fin 8) (nz : 0<z.val) : z∈C ↔ hit z.val=true := by
    constructor
    · intro zmem
      obtain ⟨i,hi,j,hj,_,eq⟩ := (hc z).mp zmem
      have rhs : (i.val ^^^ z.val)=j.val := by
        rw [← eq]
        exact (xor_small _ _ i.isLt j.isLt).2.1
      apply List.any_eq_true.mpr
      exact ⟨i.val,List.mem_range.mpr i.isLt,Bool.and_eq_true_iff.mpr
        ⟨(live i).mpr hi,by rw [rhs];exact (live j).mpr hj⟩⟩
    · intro good
      obtain ⟨i,mem,both⟩ := List.any_eq_true.mp good
      have ib := List.mem_range.mp mem
      let a : Fin 8 := ⟨i,ib⟩
      let b : Fin 8 := ⟨i ^^^ z.val,(xor_small _ _ ib z.isLt).1⟩
      obtain ⟨ba,bb⟩ := Bool.and_eq_true_iff.mp both
      have eq : (a.val ^^^ b.val)=z.val := (xor_small _ _ ib z.isLt).2.1
      have ne : a≠b := by
        intro e
        rw [e,Nat.xor_self] at eq
        omega
      exact (hc z).mpr ⟨a,(live a).mp ba,b,(live b).mp bb,ne,eq⟩
  have ceq : C.image Fin.val = R.toFinset.image Nat.succ := by
    ext s
    simp only [Finset.mem_image,List.mem_toFinset,R,List.mem_filter,List.mem_range]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have nz := nonzero z hz
      have eq : z.val-1+1=z.val := by omega
      refine ⟨z.val-1,⟨by have := z.isLt;omega,?_⟩,eq⟩
      rw [eq]
      exact (occurs z nz).mp hz
    · rintro ⟨u,⟨hu,uh⟩,rfl⟩
      let z : Fin 8 := ⟨u+1,by omega⟩
      exact ⟨z,(occurs z (Nat.zero_lt_succ u)).mpr uh,rfl⟩
  have atot : A.card=L.length := by
    rw [← Finset.card_image_of_injective A Fin.val_injective,veq]
    exact List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)
  have ctot : C.card=R.length := by
    rw [← Finset.card_image_of_injective C Fin.val_injective,ceq,
      Finset.card_image_of_injective _ (fun _ _ eq => Nat.succ.inj eq)]
    exact List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)
  rw [atot,ctot]
  exact mask_spectrum m small

theorem cube_deficit (A C : Finset (Fin 8))
    (hc : ∀ z, z∈C ↔ ∃ i∈A, ∃ j∈A, i≠j ∧ (i.val ^^^ j.val)=z.val) :
    ∃ a b e d : Nat, A.card*(A.card-1)/2=C.card+3*a+8*b+14*e+21*d ∧
      4*a+6*b+7*e+8*d≤A.card :=
  deficit_of_spectrum (cube_spectrum A C hc)

end EricksonXor

namespace EricksonXor
open Finset
open EricksonFamily

/-- XOR on a prefix of the binary cube, using exactly its nonzero differences as colors. -/
theorem prefix_pattern {n c : Nat}
    (shape : (n=4 ∧ c=3) ∨ (n=6 ∧ c=7) ∨ (n=7 ∧ c=7) ∨ (n=8 ∧ c=7)) :
    Nonempty (Pattern (Fin n) (Fin c)) := by
  classical
  obtain ⟨n8,c7,bounds,onto⟩ := prefix_data shape
  have edgeIndexLt (u v : Fin n) (ne : u ≠ v) : (u.val ^^^ v.val) - 1 < c := by
    obtain ⟨lo, hi⟩ := bounds u v ne
    omega
  let edge (u v : Fin n) : Option (Fin c) :=
    if eq : u = v then none else some ⟨(u.val ^^^ v.val) - 1, edgeIndexLt u v eq⟩
  have symm (u v : Fin n) : edge u v=edge v u := by
    by_cases eq : u=v
    · subst v; rfl
    · simp only [edge,dif_neg eq,dif_neg (Ne.symm eq),Option.some.injEq]
      apply Fin.ext
      exact congrArg (fun k : Nat => k-1) (Nat.xor_comm u.val v.val)
  have color (u v : Fin n) (ne : u≠v) (z : Fin c) :
      edge u v=some z ↔ (u.val ^^^ v.val)=z.val+1 := by
    simp only [edge,dif_neg ne,Option.some.injEq]
    have bound := bounds u v ne
    constructor
    · intro e
      have h := congrArg Fin.val e
      change (u.val ^^^ v.val)-1=z.val at h
      omega
    · intro e
      apply Fin.ext
      change (u.val ^^^ v.val)-1=z.val
      omega
  let pal (S : Finset (Fin n)) := (univ : Finset (Fin c)).filter
    (fun z => ∃ u∈S, ∃ v∈S, u≠v ∧ (u.val ^^^ v.val)=z.val+1)
  have hit (S : Finset (Fin n)) (z : Fin c) :
      z∈pal S ↔ ∃ u∈S, ∃ v∈S, u≠v ∧ (u.val ^^^ v.val)=z.val+1 := by
    simp only [pal,mem_filter,mem_univ,true_and]
  let vi (u : Fin n) : Fin 8 := ⟨u.val,Nat.lt_of_lt_of_le u.isLt n8⟩
  let ci (z : Fin c) : Fin 8 := ⟨z.val+1,by have := z.isLt; omega⟩
  have vi_inj : Function.Injective vi := by
    intro u v h
    exact Fin.ext (congrArg (fun w : Fin 8 => w.val) h)
  have ci_inj : Function.Injective ci := by
    intro s t e
    have h := congrArg Fin.val e
    change s.val+1=t.val+1 at h
    exact Fin.ext (by omega)
  refine ⟨⟨edge,symm,?_,pal,?_,?_,?_⟩⟩
  · intro u v ne
    let z : Fin c := ⟨(u.val ^^^ v.val) - 1, edgeIndexLt u v ne⟩
    refine ⟨z, (color u v ne z).mpr ?_⟩
    change (u.val ^^^ v.val) = (u.val ^^^ v.val) - 1 + 1
    have positive := (bounds u v ne).1
    omega
  · intro S z
    rw [hit]
    constructor
    · rintro ⟨u,hu,v,hv,ne,eq⟩
      exact ⟨u,hu,v,hv,ne,(color u v ne z).mpr eq⟩
    · rintro ⟨u,hu,v,hv,ne,eq⟩
      exact ⟨u,hu,v,hv,ne,(color u v ne z).mp eq⟩
  · apply Finset.eq_univ_of_forall
    intro z
    obtain ⟨u,v,ne,eq⟩ := onto z
    exact (hit _ _).mpr ⟨u,mem_univ _,v,mem_univ _,ne,eq⟩
  · intro S
    have cert := cube_deficit (S.image vi) ((pal S).image ci) (by
      intro z
      constructor
      · intro h
        obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        obtain ⟨u,hu,v,hv,ne,eq⟩ := (hit S t).mp ht
        exact ⟨vi u,mem_image_of_mem _ hu,vi v,mem_image_of_mem _ hv,vi_inj.ne ne,eq⟩
      · rintro ⟨i,hi,j,hj,ne,eq⟩
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
        have diff : u≠v := fun e => ne (congrArg vi e)
        have bound := bounds u v diff
        change (u.val ^^^ v.val)=z.val at eq
        let t : Fin c := ⟨z.val-1,by omega⟩
        have tval : t.val+1=z.val := by change z.val-1+1=z.val;omega
        exact mem_image.mpr ⟨t,(hit S t).mpr ⟨u,hu,v,hv,diff,eq.trans tval.symm⟩,Fin.ext tval⟩)
    rw [Finset.card_image_of_injective S vi_inj,Finset.card_image_of_injective (pal S) ci_inj] at cert
    obtain ⟨a,b,e,d,eq,weight⟩ := cert
    exact ⟨a,b,e,d,weight,eq.symm⟩

theorem prefix4 : Nonempty (Pattern (Fin 4) (Fin 3)) := prefix_pattern (by decide)
theorem prefix6 : Nonempty (Pattern (Fin 6) (Fin 7)) := prefix_pattern (by decide)
theorem prefix7 : Nonempty (Pattern (Fin 7) (Fin 7)) := prefix_pattern (by decide)
theorem prefix8 : Nonempty (Pattern (Fin 8) (Fin 7)) := prefix_pattern (by decide)

end EricksonXor
