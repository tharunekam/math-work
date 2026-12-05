module

prelude
public import SignedPacking
public import CubicLimitCells
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace Erdos41.CubicLimitPacking
open Finset
open scoped BigOperators

abbrev Slots := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Index := Sigma (fun _ : ℕ => Slots)

def amount (L v k : ℕ) := v*4^(L-k)

def choices (L v k : ℕ) : Finset Slots :=
  (range (8^k)) ×ˢ ((range (8^k)) ×ˢ ((range (amount L v k)) ×ˢ
    ((range (amount L v k)) ×ˢ (range (amount L v k)))))

def packets (L v : ℕ) : Finset Index := (range L).sigma (choices L v)
def leftBin (k x : ℕ) := 8^k+x
def rightBin (k y : ℕ) := 2*8^k+y

def triple (site : ℕ → ℕ → ℕ → ℕ) (z : Index) : ℕ × ℕ × ℕ :=
  let i := leftBin z.1 z.2.1
  let j := rightBin z.1 z.2.2.1
  (site z.1 i z.2.2.2.1,site z.1 j z.2.2.2.2.1,site z.1 (i+j) z.2.2.2.2.2)

def InCell (H b x : ℕ) := b*H<x ∧ x≤(b+1)*H

theorem packet_card (L v : ℕ) : (packets L v).card=L*(v^3*64^L) := by
  unfold packets
  rw [Finset.card_sigma]
  have each (k : ℕ) (hk : k∈range L) : (choices L v k).card=v^3*64^L := by
    have bound := CubicLimitCells.packet_size L k (Nat.le_of_lt (mem_range.mp hk)) v
    simp only [choices,card_product,card_range,amount]
    calc
      _ = (8^k)^2*(v*4^(L-k))^3 := by ring
      _ = _ := bound
  rw [Finset.sum_congr rfl each]
  simp [Nat.mul_comm]

private theorem cell_eq {H i j x y : ℕ} (a : InCell H i x) (b : InCell H j y)
    (eq : x=y) : i=j := by
  rcases a with ⟨al,ah⟩
  rcases b with ⟨bl,bh⟩
  by_cases lt : i<j
  · have h := Nat.mul_le_mul_right H (show i+1≤j by omega)
    omega
  by_cases gt : j<i
  · have h := Nat.mul_le_mul_right H (show j+1≤i by omega)
    omega
  omega

private theorem shell_eq {k l i : ℕ} (ka : 8^k≤i) (kb : i<2*8^k)
    (la : 8^l≤i) (lb : i<2*8^l) : k=l := by
  by_cases a : k<l
  · have p := Nat.pow_le_pow_right (by decide : 0<8) (show k+1≤l by omega)
    rw [Nat.pow_succ] at p
    omega
  by_cases b : l<k
  · have p := Nat.pow_le_pow_right (by decide : 0<8) (show l+1≤k by omega)
    rw [Nat.pow_succ] at p
    omega
  omega

private theorem data {L v k x y a b c : ℕ}
    (h : (⟨k,(x,y,a,b,c)⟩ : Index)∈packets L v) :
    k<L ∧ x<8^k ∧ y<8^k ∧ a<amount L v k ∧ b<amount L v k ∧ c<amount L v k := by
  simpa only [packets,choices,Finset.mem_sigma,Finset.mem_product,Finset.mem_range] using h

/-- Uniformly populated adjacent cells at many disjoint multiplicative
scales yield too many uncancelled signed triples in one integer window. -/
theorem capacity {A : Set ℕ} (B3 : NtupleCondition A 3) (L v H : ℕ)
    (site : ℕ → ℕ → ℕ → ℕ)
    (valid : ∀k<L,∀b,8^k≤b → b<5*8^k → ∀u<amount L v k,
      site k b u∈A ∧ InCell H b (site k b u))
    (distinct : ∀k<L,∀b,8^k≤b → b<5*8^k → ∀u<amount L v k,∀w<amount L v k,
      site k b u=site k b w → u=w) :
    L*(v^3*64^L)≤4*H+1 := by
  classical
  have indices {k x y : ℕ} (hx : x<8^k) (hy : y<8^k) :
      8^k≤leftBin k x ∧ leftBin k x<2*8^k ∧ 2*8^k≤rightBin k y ∧ rightBin k y<3*8^k ∧
      0<leftBin k x := by
    have rp : 0<(8:ℕ)^k := Nat.pow_pos (by decide)
    unfold leftBin rightBin
    omega
  have rows {k x y a b c : ℕ} (h : (⟨k,(x,y,a,b,c)⟩ : Index)∈packets L v) :
      (site k (leftBin k x) a∈A ∧ InCell H (leftBin k x) (site k (leftBin k x) a)) ∧
      (site k (rightBin k y) b∈A ∧ InCell H (rightBin k y) (site k (rightBin k y) b)) ∧
      (site k (leftBin k x+rightBin k y) c∈A ∧ InCell H (leftBin k x+rightBin k y)
        (site k (leftBin k x+rightBin k y) c)) := by
    obtain ⟨hk,hx,hy,ha,hb,hc⟩ := data h
    obtain ⟨il,iu,jl,ju,ip⟩ := indices hx hy
    exact And.intro (valid k hk (leftBin k x) il (by omega) a ha)
      (And.intro (valid k hk (rightBin k y) (by omega) (by omega) b hb)
        (valid k hk (leftBin k x+rightBin k y) (by omega) (by omega) c hc))
  let S := (packets L v).image (triple site)
  have inject : Set.InjOn (triple site) (packets L v) := by
    rintro ⟨k,x,y,a,b,c⟩ h₁ ⟨l,x',y',a',b',c'⟩ h₂ eq
    obtain ⟨hk,hx,hy,ha,hb,hc⟩ := data h₁
    obtain ⟨hl,hx',hy',ha',hb',hc'⟩ := data h₂
    obtain ⟨il,iu,jl,ju,ip⟩ := indices hx hy
    obtain ⟨il',iu',jl',ju',ip'⟩ := indices hx' hy'
    obtain ⟨⟨_,xc⟩,⟨_,yc⟩,⟨_,zc⟩⟩ := rows h₁
    obtain ⟨⟨_,xc'⟩,⟨_,yc'⟩,⟨_,zc'⟩⟩ := rows h₂
    change (site k (leftBin k x) a,site k (rightBin k y) b,site k (leftBin k x+rightBin k y) c)=
      (site l (leftBin l x') a',site l (rightBin l y') b',site l (leftBin l x'+rightBin l y') c') at eq
    have sx := congrArg (fun t : ℕ × ℕ × ℕ => t.1) eq
    have sy := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) eq
    have sz := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) eq
    have bi := cell_eq xc xc' sx
    have bj := cell_eq yc yc' sy
    have kl : k=l := shell_eq il iu (by simpa only [bi] using il') (by simpa only [bi] using iu')
    subst l
    have xi : x=x' := by unfold leftBin at bi; omega
    have yi : y=y' := by unfold rightBin at bj; omega
    subst x'
    subst y'
    have aa := distinct k hk _ il (by omega) a ha a' ha' sx
    have bb := distinct k hk _ (by omega) (by omega) b hb b' hb' sy
    have cc := distinct k hk _ (by omega) (by omega) c hc c' hc' sz
    subst a'
    subst b'
    subst c'
    rfl
  have bounded := signed_triples_symmetric_window B3 S (2*H) (by
    intro t ht
    obtain ⟨⟨k,x,y,a,b,c⟩,ht,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hk,hx,hy,ha,hb,hc⟩ := data ht
    obtain ⟨il,iu,jl,ju,ip⟩ := indices hx hy
    obtain ⟨⟨ax,xl,xu⟩,⟨ay,yl,yu⟩,⟨az,zl,zu⟩⟩ := rows ht
    have xy := Nat.mul_le_mul_right H (show leftBin k x+1≤rightBin k y by omega)
    have yz := Nat.mul_le_mul_right H (show rightBin k y+1≤leftBin k x+rightBin k y by omega)
    simp only [Nat.add_mul,Nat.one_mul] at xl xu yl yu zl zu xy yz
    dsimp only [triple]
    exact ⟨ax,ay,az,by omega,by omega,by omega,by push_cast; omega,by push_cast; omega⟩)
  have size : S.card=(packets L v).card := Finset.card_image_of_injOn inject
  rw [size,packet_card] at bounded
  omega

end Erdos41.CubicLimitPacking
#print axioms Erdos41.CubicLimitPacking.capacity
