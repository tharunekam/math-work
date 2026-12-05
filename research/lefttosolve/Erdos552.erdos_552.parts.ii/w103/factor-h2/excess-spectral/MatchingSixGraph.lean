import SixLabels

/-! Force the nine odd four-cycles in the actual degree-six quotient. -/
namespace Ramsey552.MatchingSixGraph
open EdgePentagons RegularOrders PerfectLeave MatchingPairs MatchingSigns SixFrame SixLabels

private def known (a b : Fin 16) : Prop :=
  (1≤b.val ∧ b.val<7 ∧ footprint a (ix (b.val-1))) ∨
  (1≤a.val ∧ a.val<7 ∧ footprint b (ix (a.val-1)))

private instance (a b : Fin 16) : Decidable (known a b) := by unfold known;infer_instance

private theorem closes (a b c d e f : Fin 6) (nd : [a,b,c,d,e,f].Nodup)
    (ab : ring a b) (bc : ring b c) (cd : ring c d) (de : ring d e) : ring f a ∧ ring f e := by
  have sym : ∀u v : Fin 6,ring u v→ring v u := by decide
  have loop : ∀u : Fin 6,¬ring u u := by decide
  have distinct : ∀u:Fin 6,suc u≠prev u := by decide
  have only (x y z v : Fin 6) (yz:y≠z) (xy:ring x y) (xz:ring x z) (xv:ring x v) : v=y∨v=z := by
    unfold ring at xy xz xv
    grind
  have mem (z : Fin 6) : z∈[a,b,c,d,e,f] := by
    apply Classical.byContradiction
    intro no
    have all := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset
      (l₂:=List.finRange 6) (fun i _=>List.mem_finRange i)
    simp at all
  have n0:=nd
  simp at n0
  have ends (z : Fin 6) (fz:ring f z) : z=a ∨ z=e := by
    have m:=mem z;simp at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · have which:=only _ _ _ _ (by grind : a≠c) (sym _ _ ab) bc (sym _ _ fz);grind
    · have which:=only _ _ _ _ (by grind : b≠d) (sym _ _ bc) cd (sym _ _ fz);grind
    · have which:=only _ _ _ _ (by grind : c≠e) (sym _ _ cd) de (sym _ _ fz);grind
    · exact Or.inr rfl
    · exact (loop _ fz).elim
  have e1:=ends (suc f) (Or.inl rfl)
  have e2:=ends (prev f) (Or.inr rfl)
  have ne:=distinct f
  unfold ring
  grind

private theorem close_path {Y : Type} {A : Y→Y→Prop} (p : Parameters A)
    (x a b c d e f : Y) (nd : [a,b,c,d,e,f].Nodup)
    (na : A x a) (nb : A x b) (nc : A x c) (ndx : A x d) (ne : A x e) (nf : A x f)
    (ab : A a b) (bc : A b c) (cd : A c d) (de : A d e) : A f a ∧ A f e := by
  obtain ⟨ch⟩:=chart p x
  obtain ⟨i,rfl⟩:=(ch.covers a).mp na
  obtain ⟨j,rfl⟩:=(ch.covers b).mp nb
  obtain ⟨k,rfl⟩:=(ch.covers c).mp nc
  obtain ⟨l,rfl⟩:=(ch.covers d).mp ndx
  obtain ⟨m,rfl⟩:=(ch.covers e).mp ne
  obtain ⟨q,rfl⟩:=(ch.covers f).mp nf
  have distinct : [i,j,k,l,m,q].Nodup := by
    have nh (u w : Fin 6) : ch.node u = ch.node w ↔ u = w := ⟨ch.inj u w,congrArg ch.node⟩
    simpa [nh] using nd
  have result:=closes _ _ _ _ _ _ distinct ((ch.within _ _).mp ab) ((ch.within _ _).mp bc)
    ((ch.within _ _).mp cd) ((ch.within _ _).mp de)
  exact ⟨(ch.within _ _).mpr result.1,(ch.within _ _).mpr result.2⟩

private def small (x : Nat) : Fin 16 := ⟨x%16,by omega⟩

theorem excluded {n : Nat} (G : Graph (Fin n)) (reg : Degree G 6) (order : n+6=6*6+2) : False := by
  obtain ⟨m,h⟩ := MatchingOrder.exists_matching G reg order
  let p := actual reg h
  let root := leader h (⟨0,by omega⟩:Fin n)
  obtain ⟨v,inj,marks⟩ := frame p root
  let A := quotient G m
  have k0 (a b : Fin 16) (kn : known a b) : A (v a) (v b) := by
    have posId : ∀u:Fin 16,1≤u.val→u.val<7→pos (ix (u.val-1))=u := by decide
    rcases kn with ⟨lo,hi,yes⟩|⟨lo,hi,yes⟩
    · have ed := (marks a _).mpr yes
      rwa [posId b lo hi] at ed
    · have ed := (marks b _).mpr yes
      rw [posId a lo hi] at ed
      exact p.sym ed
  have force (x a b c d e f : Fin 16) (nd : [a,b,c,d,e,f].Nodup)
      (pres : known x a ∧ known x b ∧ known x c ∧ known x d ∧ known x e ∧ known x f ∧
        known a b ∧ known b c ∧ known c d ∧ known d e) :
      A (v f) (v a) ∧ A (v f) (v e) := by
    obtain ⟨na,nb,nc,ndx,ne,nf,ab,bc,cd,de⟩:=pres
    have finj (u w : Fin 16) : v u=v w ↔ u=w := ⟨inj u w,congrArg v⟩
    have ndv : [v a,v b,v c,v d,v e,v f].Nodup := by simpa [finj] using nd
    exact close_path p _ _ _ _ _ _ _ ndv (k0 _ _ na) (k0 _ _ nb) (k0 _ _ nc) (k0 _ _ ndx)
      (k0 _ _ ne) (k0 _ _ nf) (k0 _ _ ab) (k0 _ _ bc) (k0 _ _ cd) (k0 _ _ de)
  have row0:=force 1 12 6 0 2 7 13 (by decide) (by decide)
  have row1:=force 2 7 1 0 3 8 14 (by decide) (by decide)
  have row3:=force 4 9 3 0 5 10 13 (by decide) (by decide)
  have row4:=force 5 10 4 0 6 11 14 (by decide) (by decide)
  apply no_nine reg h (fun i=>(v (small i)).val)
  · intro i j mi mj ne
    have bound (u : Nat) (mem : u∈labels) : u<16 := by simp [labels] at mem;omega
    apply separate h
    intro eq
    have smeq:=inj _ _ eq
    have vals:=congrArg Fin.val smeq
    simp [small,Nat.mod_eq_of_lt (bound _ mi),Nat.mod_eq_of_lt (bound _ mj)] at vals
    exact ne vals
  · intro i j mem
    change A (v (small i)) (v (small j))
    simp only [links,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals first | exact k0 _ _ (by decide) | exact p.sym row0.2 | exact p.sym row1.1 |
      exact p.sym row3.2 | exact p.sym row4.1

#print axioms excluded
end Ramsey552.MatchingSixGraph
