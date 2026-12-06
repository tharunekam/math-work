import W390LinkVC

/-! The seven-vertex partition obstruction in the link of a clean triple system. -/

namespace W390PartitionLink

variable {V : Type*}

/-- A four-clique and three independent vertices with clique neighborhoods
{a}, {b}, and {c,d}, respectively. -/
def PartitionAt (A : V → V → Bool) (a b c d x y z : V) : Prop :=
  A a b = true ∧ A a c = true ∧ A a d = true ∧
  A b c = true ∧ A b d = true ∧ A c d = true ∧
  A x y = false ∧ A x z = false ∧ A y z = false ∧
  A x a = true ∧ A x b = false ∧ A x c = false ∧ A x d = false ∧
  A y a = false ∧ A y b = true ∧ A y c = false ∧ A y d = false ∧
  A z a = false ∧ A z b = false ∧ A z c = true ∧ A z d = true

def AvoidsPartition (A : V → V → Bool) : Prop :=
  ∀ a b c d x y z, ¬ PartitionAt A a b c d x y z

private theorem bit_value {e : V → V → V → Fin 2} {p u v : V} {b : Bool}
    (h : W390LinkVC.link e p u v = b) : (e p u v : ℕ) = b.toNat := by
  cases b with
  | true => exact of_decide_eq_true h
  | false =>
    change (e p u v : ℕ) = 0
    have hn : (e p u v : ℕ) ≠ 1 := of_decide_eq_false h
    have bound := (e p u v).isLt
    omega

set_option maxHeartbeats 2000000 in
/-- Every clean link excludes the independent neighborhood partition 1+1+2
of a four-clique. The eight host slots may repeat. -/
theorem clean_avoidsPartition {e : V → V → V → Fin 2}
    (hc : W390LinkVC.CleanLaw e) (p : V)
    (symm : ∀ u v, W390LinkVC.link e p u v = W390LinkVC.link e p v u) :
    AvoidsPartition (W390LinkVC.link e p) := by
  intro a b c d x y z h
  obtain ⟨hab, hac, had, hbc, hbd, hcd, hxy, hxz, hyz,
    hxa, hxb, hxc, hxd, hya, hyb, hyc, hyd, hza, hzb, hzc, hzd⟩ := h
  have pab : (e p a b : ℕ) = 1 := bit_value hab
  have pac : (e p a c : ℕ) = 1 := bit_value hac
  have pbc : (e p b c : ℕ) = 1 := bit_value hbc
  have pad : (e p a d : ℕ) = 1 := bit_value had
  have pbd : (e p b d : ℕ) = 1 := bit_value hbd
  have pcd : (e p c d : ℕ) = 1 := bit_value hcd
  have pax : (e p a x : ℕ) = 1 := bit_value ((symm a x).trans hxa)
  have pbx : (e p b x : ℕ) = 0 := bit_value ((symm b x).trans hxb)
  have pcx : (e p c x : ℕ) = 0 := bit_value ((symm c x).trans hxc)
  have pdx : (e p d x : ℕ) = 0 := bit_value ((symm d x).trans hxd)
  have pay : (e p a y : ℕ) = 0 := bit_value ((symm a y).trans hya)
  have pby : (e p b y : ℕ) = 1 := bit_value ((symm b y).trans hyb)
  have pcy : (e p c y : ℕ) = 0 := bit_value ((symm c y).trans hyc)
  have pdy : (e p d y : ℕ) = 0 := bit_value ((symm d y).trans hyd)
  have pxy : (e p x y : ℕ) = 0 := bit_value hxy
  have paz : (e p a z : ℕ) = 0 := bit_value ((symm a z).trans hza)
  have pbz : (e p b z : ℕ) = 0 := bit_value ((symm b z).trans hzb)
  have pcz : (e p c z : ℕ) = 1 := bit_value ((symm c z).trans hzc)
  have pdz : (e p d z : ℕ) = 1 := bit_value ((symm d z).trans hzd)
  have pxz : (e p x z : ℕ) = 0 := bit_value hxz
  have pyz : (e p y z : ℕ) = 0 := bit_value hyz
  -- Pivot quartets force the eighteen nonpivot bits used below.
  have habc : (e a b c : ℕ) = 0 := by
    have law := (hc p a b c).2
    have bound := (e a b c).isLt
    omega
  have habd : (e a b d : ℕ) = 0 := by
    have law := (hc p a b d).2
    have bound := (e a b d).isLt
    omega
  have hacd : (e a c d : ℕ) = 0 := by
    have law := (hc p a c d).2
    have bound := (e a c d).isLt
    omega
  have hbcd : (e b c d : ℕ) = 0 := by
    have law := (hc p b c d).2
    have bound := (e b c d).isLt
    omega
  have hbcx : (e b c x : ℕ) = 1 := by
    have law := (hc p b c x).1
    have bound := (e b c x).isLt
    omega
  have hcdx : (e c d x : ℕ) = 1 := by
    have law := (hc p c d x).1
    have bound := (e c d x).isLt
    omega
  have hacy : (e a c y : ℕ) = 1 := by
    have law := (hc p a c y).1
    have bound := (e a c y).isLt
    omega
  have hcdy : (e c d y : ℕ) = 1 := by
    have law := (hc p c d y).1
    have bound := (e c d y).isLt
    omega
  have haxy : (e a x y : ℕ) = 1 := by
    have law := (hc p a x y).1
    have bound := (e a x y).isLt
    omega
  have hbxy : (e b x y : ℕ) = 1 := by
    have law := (hc p b x y).1
    have bound := (e b x y).isLt
    omega
  have habz : (e a b z : ℕ) = 1 := by
    have law := (hc p a b z).1
    have bound := (e a b z).isLt
    omega
  have hcdz : (e c d z : ℕ) = 0 := by
    have law := (hc p c d z).2
    have bound := (e c d z).isLt
    omega
  have haxz : (e a x z : ℕ) = 1 := by
    have law := (hc p a x z).1
    have bound := (e a x z).isLt
    omega
  have hcxz : (e c x z : ℕ) = 1 := by
    have law := (hc p c x z).1
    have bound := (e c x z).isLt
    omega
  have hdxz : (e d x z : ℕ) = 1 := by
    have law := (hc p d x z).1
    have bound := (e d x z).isLt
    omega
  have hbyz : (e b y z : ℕ) = 1 := by
    have law := (hc p b y z).1
    have bound := (e b y z).isLt
    omega
  have hcyz : (e c y z : ℕ) = 1 := by
    have law := (hc p c y z).1
    have bound := (e c y z).isLt
    omega
  have hdyz : (e d y z : ℕ) = 1 := by
    have law := (hc p d y z).1
    have bound := (e d y z).isLt
    omega

  by_cases hacx : (e a c x : ℕ) = 1
  · have hacz : (e a c z : ℕ) = 0 := by
      have law := (hc a c x z).2
      have bound := (e a c z).isLt
      omega
    have hbcz : (e b c z : ℕ) = 1 := by
      have law := (hc a b c z).1
      have bound := (e b c z).isLt
      omega
    have hbdz : (e b d z : ℕ) = 1 := by
      have law := (hc b c d z).1
      have bound := (e b d z).isLt
      omega
    have hbcy : (e b c y : ℕ) = 0 := by
      have law := (hc b c y z).2
      have bound := (e b c y).isLt
      omega
    have hbdy : (e b d y : ℕ) = 0 := by
      have law := (hc b d y z).2
      have bound := (e b d y).isLt
      omega
    have contradiction := (hc b c d y).1
    omega
  · have hacxzero : (e a c x : ℕ) = 0 := by
      have bound := (e a c x).isLt
      omega
    have habx : (e a b x : ℕ) = 1 := by
      have law := (hc a b c x).1
      have bound := (e a b x).isLt
      omega
    have haby : (e a b y : ℕ) = 0 := by
      have law := (hc a b x y).2
      have bound := (e a b y).isLt
      omega
    have hadx : (e a d x : ℕ) = 1 := by
      have law := (hc a c d x).1
      have bound := (e a d x).isLt
      omega
    have hadz : (e a d z : ℕ) = 0 := by
      have law := (hc a d x z).2
      have bound := (e a d z).isLt
      omega
    have hbcy : (e b c y : ℕ) = 1 := by
      have law := (hc a b c y).1
      have bound := (e b c y).isLt
      omega
    have hbdz : (e b d z : ℕ) = 1 := by
      have law := (hc a b d z).1
      have bound := (e b d z).isLt
      omega
    have hbcz : (e b c z : ℕ) = 1 := by
      have law := (hc b c d z).1
      have bound := (e b c z).isLt
      omega
    have contradiction := (hc b c y z).2
    omega

end W390PartitionLink
