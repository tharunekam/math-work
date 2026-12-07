module
public import SingleEdgeProfiles
public section

namespace Erdos132.SingleEdgeProfiles

theorem degree_le_mass8 : ∀ (i : Fin 14) (x : Fin 8) (c : Fin 4),
    degree 8 (word8 i) x c ≤ mass 8 (word8 i) c := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem degree_le_mass9 : ∀ (i : Fin 4) (x : Fin 9) (c : Fin 4),
    degree 9 (word9 i) x c ≤ mass 9 (word9 i) c := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

/-- Flipping the two deletion charts preserves each total frequency.
The only quantitative premise is that deleting a site cannot generate edges. -/
theorem reverse_total {h k a b : Nat} (ak : a≤h) (bk : b≤k)
    (compatible : h-a=k-b) : h+b=k+a := by omega

private theorem reverse8 (i j : Fin 14) (x y : Fin 8) (l : Fin 4)
    (p q : Fin 4 → Fin 4) (qp : ∀ c, q (p c)=c) (pq : ∀ c, p (q c)=c)
    (shared : ∀ c, common 8 (word8 i) x c = common 8 (word8 j) y (p c))
    (heavy : ∀ c, c≠l → 9 < mass 8 (word8 i) c + degree 8 (word8 j) y (p c)) :
    ∀ c, c ≠ p l → 9 < mass 8 (word8 j) c + degree 8 (word8 i) x (q c) := by
  intro c ne
  have eql := shared (q c)
  rw [pq] at eql
  have band := reverse_total (degree_le_mass8 i x (q c)) (degree_le_mass8 j y c) eql
  have different : q c≠l := fun h => ne ((pq c).symm.trans (congrArg p h))
  have h := heavy (q c) different
  rw [pq,band] at h
  exact h

/-- Three popular colours force both deletions to have the same regular
template; neither chart is assumed to pass a numerical gate. -/
theorem regular_pair8 (i j : Fin 14) (x y : Fin 8) (l : Fin 4)
    (p q : Fin 4 → Fin 4) (qp : ∀ c, q (p c)=c) (pq : ∀ c, p (q c)=c)
    (shared : ∀ c, common 8 (word8 i) x c = common 8 (word8 j) y (p c))
    (heavy : ∀ c, c≠l → 9 < mass 8 (word8 i) c + degree 8 (word8 j) y (p c)) :
    i=7 ∧ j=7 := by
  have pi : ∀ {a b}, p a = p b → a=b := fun {a b} h => (qp a).symm.trans ((congrArg q h).trans (qp b))
  have qi : ∀ {a b}, q a = q b → a=b := fun {a b} h => (pq a).symm.trans ((congrArg p h).trans (pq b))
  have sh' : ∀ c, common 8 (word8 j) y c = common 8 (word8 i) x (q c) := by
    intro c
    simpa only [pq] using (shared (q c)).symm
  have he' := reverse8 i j x y l p q qp pq shared heavy
  have canA : Could 8 (word8 i) x cap8 l := by
    intro c ne
    have b := bound8 j y (p c)
    rw [←shared c] at b
    have h := heavy c ne
    omega
  have canB : Could 8 (word8 j) y cap8 (p l) := by
    intro c ne
    have b := bound8 i x (q c)
    rw [←sh' c] at b
    have h := he' c ne
    omega
  exact ⟨forced8 i j x y l (p l) p pi shared heavy canB,
    forced8 j i y x (p l) l q qi sh' he' canA⟩

theorem all_eleven9 (i j : Fin 4) (x y : Fin 9) (l : Fin 4)
    (p q : Fin 4 → Fin 4) (pq : ∀ c, p (q c)=c)
    (shared : ∀ c, common 9 (word9 i) x c = common 9 (word9 j) y (p c))
    (heavy : ∀ c, c≠l → 10 < mass 9 (word9 i) c + degree 9 (word9 j) y (p c)) :
    ∀ c, mass 9 (word9 i) c + degree 9 (word9 j) y (p c) = 11 := by
  apply forced9 i j x y l (p l) p shared heavy
  intro c ne
  have sh := shared (q c)
  rw [pq] at sh
  have both := reverse_total (degree_le_mass9 i x (q c)) (degree_le_mass9 j y c) sh
  have diff : q c≠l := fun h => ne ((pq c).symm.trans (congrArg p h))
  have h := heavy (q c) diff
  rw [pq,both] at h
  have b := bound9 i x (q c)
  rw [sh] at b
  omega

end Erdos132.SingleEdgeProfiles
#print axioms Erdos132.SingleEdgeProfiles.regular_pair8
#print axioms Erdos132.SingleEdgeProfiles.all_eleven9
