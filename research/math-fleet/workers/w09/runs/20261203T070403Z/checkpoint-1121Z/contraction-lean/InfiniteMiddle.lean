import ModeratePuts
import MidReference
import LargeNLowG

namespace MO121687.Full

/-- All remaining non-dense components above the finite-dimensional cutoff. -/
theorem infinite_middle_certificate (k g n s : ℕ) (hn : k+g=n) (hn229 : 229≤n)
    (hg : 2≤g) (hs : s<n) (hq : baseline n s=0) (hdense : 34*(s-1)<31*(n-1)) :
    ComponentCertificate k g 0 s (singletons n s) := by
  by_cases hlarge : 15≤g
  · exact infinite_moderate_qZero k g n s hn hlarge hn229 hs hq
  have hmod := Nat.mod_add_div (baseSlots n s) n
  change (baseSlots n s)/n=0 at hq
  rw [hq,Nat.mul_zero,Nat.add_zero] at hmod
  have hbase : baseSlots n s<n := by
    rw [←hmod]
    exact Nat.mod_lt _ (by omega)
  have hmid : n≤2*s+1 := by dsimp [baseSlots] at hbase; omega
  have hb : singletons n s=2*n-2-2*s := by
    change (baseSlots n s)%n=_
    rw [hmod]
    dsimp [baseSlots]
    omega
  rw [hb,show k=n-g by omega]
  by_cases hlow : g≤10
  · exact MO121687.TopBox.largeN_cert_2_10 hn229 (by omega) hmid hdense hg hlow
  · exact MO121687.InfiniteGrid.infinite_11_14 hn229 (by omega) hmid hdense (by omega) (by omega)

end MO121687.Full

#print axioms MO121687.Full.infinite_middle_certificate
