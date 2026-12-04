import W19LateQuotaPrefix
import W19LateQuotaTailGeometry
import W19CertificateSoundness

/-!
A complete finite certificate for the nonflat late-quota marked family:
AB and AC use arbitrary independent parameters u,v; BC uses r+4. The
same word realizes all six prescribed, independently sized profiles.
-/

namespace W19LateQuotaCertificate

open W19ClockTraps W19EventModel W19GapTree W19NestFirstGeometry W19LateQuotaClocks
  W19LateQuotaPrefix W19JoinedOwners W19LateQuotaTailGeometry W19OddFlatTail

def pair (k : ℕ) : PairProfile := ⟨7+k,xfun (7+k+1),yfun (7+k)⟩
def profiles (u v r : ℕ) : Profiles := ⟨pair u,pair v,pair (r+4)⟩

theorem xeventual (i : ℕ) (h : 7≤i) : X i=1 := by
  have h₃ : i≠3 := by omega
  have h₅ : i≠5 := by omega
  have h₆ : i≠6 := by omega
  simp [X,h₃,h₅,h₆]

theorem yeventual (i : ℕ) (h : 2≤i) : Y i=1 := by
  have h₁ : i≠1 := by omega
  simp [Y,h₁]

theorem first_exact (k : ℕ) : List.ofFn (pair k).first=firstGaps k := by
  change List.ofFn (xfun (7+(k+1))) = _
  rw [@List.ofFn_add ℕ 7 (k+1) (xfun (7+(k+1)))]
  have h : (fun i : Fin (k+1) => xfun (7+(k+1)) (i.natAdd 7))=(fun _ => 1) := by
    funext i
    exact xeventual _ (Nat.le_add_right _ _)
  rw [h,List.ofFn_const]
  rfl

theorem second_exact (k : ℕ) : List.ofFn (pair k).second=secondGaps k := by
  change List.ofFn (yfun (7+k)) = _
  rw [@List.ofFn_add ℕ 7 k (yfun (7+k))]
  have h : (fun i : Fin k => yfun (7+k) (i.natAdd 7))=(fun _ => 1) := by
    funext i
    apply yeventual
    change 2≤7+i.val
    omega
  rw [h,List.ofFn_const]
  unfold secondGaps
  rw [Nat.add_comm k 5,List.replicate_add]
  rfl

private theorem flat_join (F : ℕ → ℕ) (m n : ℕ) (h : ∀ a, m≤a → F a=1) (i : Fin (m+n)) :
    joinGaps (fun a : Fin m => F a.val) (ones n) i=F i.val := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [joinGaps,Fin.addCases_left,Fin.val_castAdd]
  · simpa only [joinGaps,Fin.addCases_right,ones,Fin.val_natAdd] using
      (h (m+b.val) (Nat.le_add_right _ _)).symm

private theorem xjoin {m n} (hm : 7≤m) (i : Fin (m+n)) :
    joinGaps (xfun m) (ones n) i=X i.val :=
  flat_join X m n (fun a ha => xeventual a (hm.trans ha)) i

private theorem yjoin {m n} (hm : 2≤m) (i : Fin (m+n)) :
    joinGaps (yfun m) (ones n) i=Y i.val :=
  flat_join Y m n (fun a ha => yeventual a (hm.trans ha)) i

theorem ends_exact (u v r : ℕ) : terminalClocks (profiles u v r)=familyEnds u v r := by
  simp only [terminalClocks,profiles,pair,familyEnds,Clocks.mk.injEq]
  omega

def certificate (u v r : ℕ) :
    Certificate 3 (profiles u v r) (W19LateQuotaClocks.word u v r) := by
  obtain ⟨ha,hb,hc⟩ := owner_words u v r 1
  refine ⟨?_,?_,?_,?_⟩
  · rw [ends_exact]
    exact complete u v r
  · apply reindex (extend aCert a_end v u (by decide) ha) (by rfl) (by rfl)
    · exact xjoin (by decide)
    · exact xjoin (by decide)
  · apply reindex (extend bCert b_end r u (by decide) hb)
      (by change 6+(u+1)=7+u; omega) (by change 11+(r+1)=7+(r+4)+1; omega)
    · exact yjoin (by decide)
    · exact xjoin (by decide)
  · apply reindex (extend cCert c_end r v (by decide) hc)
      (by change 6+(v+1)=7+v; omega) (by change 10+(r+1)=7+(r+4); omega)
    · exact yjoin (by decide)
    · exact yjoin (by decide)

theorem sound (u v r : ℕ) :
    let c := certificate u v r
    Runs (terminalClocks (profiles u v r)) zeroClocks (terminalClocks (profiles u v r)) ∧
      OwnerGeometry c.ownerA ∧ OwnerGeometry c.ownerB ∧ OwnerGeometry c.ownerC :=
  (certificate u v r).sound

end W19LateQuotaCertificate
