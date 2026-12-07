module
prelude
public import ListTripleBridge
public import Init.Data.Nat.Div.Lemmas

/-!
# Rounding a dilation gives uniform residue counts up to rank exponent three sevenths

Let $a_1<a_2<\cdots$ be any ordinary integer B₃ sequence of nonnegative sites. For almost every $\alpha$ in any fixed bounded interval of positive length contained in $(3,\infty)$, the row
$$ b_i=\lfloor\alpha a_i\rfloor $$
is ordinary B₃ and satisfies the following estimate simultaneously. For $N\ge2$, every interval $I\subseteq[1,N]$ of $L\ge1$ consecutive ranks, every integer $1\le q\le N$, and every residue $r$ modulo $q$,
$$
 \left|\#\{i\in I:b_i\equiv r\pmod q\}-\frac Lq\right|
 \le C_\alpha N^{1/6}L^{1/3}q^{1/6}(\log(2N))^2.                 \tag{1}
$$
The constant can depend on the input row. For prefixes there is the sharper logarithmic factor
$$
 \left|\#\{i\le n:b_i\equiv r\pmod q\}-\frac nq\right|
 \le C_\alpha \sqrt n\,q^{1/6}(\log(2n))^{3/2},\qquad 1\le q\le n. \tag{2}
$$
In particular the counts are $(1+o(1))n/q$ uniformly for every residue of every modulus $q\le n^{3/7}/(\log(2n))^2$. The moving-block relative error also tends to zero whenever $N q^7(\log(2N))^{12}=o(L^4)$.

**Equivalence with failure of Erdős 41.** A bounded-cubic ordinary B₃ sequence exists if and only if one exists satisfying (1) and (2). Given an input price $a_i\le Di^3$ and any $\epsilon>0$, an output price $(3+\epsilon)D$ suffices: choose $3<\alpha<3+\epsilon$. The reverse direction just uses the output row. This statement concerns an actual new integer set at bounded price. In particular every fixed nontrivial rational character averages to zero on it. It can serve as the aperiodic input in [the high-order representation theorem](UniformHighOrderRepresentation.md). This replaces equidistribution at finitely many prescribed rational angles by simultaneous control of every cell of a growing collection of moduli. No sharpness of the exponent $3/7$ is asserted.

## Preservation and single-frequency moments

In an equality of two triples of the $b_i$, the difference between $\alpha$ times the original integer triple sums has absolute value strictly less than three, by subtracting the sums of the fractional parts. For $\alpha\ge3$ this forces the original sums to be equal. The B₃ condition identifies the ranks, including repeated ranks. Strict increase follows from $\alpha\ge1$.

Give the slope interval normalized Lebesgue measure, and put $S_J(\beta)=\sum_{i\in J}\exp(2\pi\mathrm i a_i\beta)$ for a fixed set of $s$ ranks. Orthogonality and ordinary B₃ give $\int_0^1 |S_J|^6\le6s^3$: for any ordered triple of ranks, its sum has at most six ordered presentations. If $k,q\ge1$, changing variables in the slope average and covering the resulting interval by full periods gives
$$
 \|S_J(k\alpha/q)\|_{L^6(d\alpha)}
 \le C (1+q/k)^{1/6}\sqrt{s}.
$$
Here and below the deterministic constant may depend on the fixed slope interval.

For $N=2^v$, decompose each prefix through $N$ into at most one interval at each level of the nested dyadic partition of $[1,N]$. At level $j$ there are $2^j$ intervals of length $N2^{-j}$. The sixth power of their maximum is bounded by the sum of their sixth powers. Minkowski followed by summation of $2^{-j/3}$ therefore gives
$$
 \left\|\max_{m\le N}|S_{[1,m]}(k\alpha/q)|\right\|_6
 \le C'(1+q/k)^{1/6}\sqrt N .
$$

## A narrow interval estimate with no power loss in the modulus

Membership of $\lfloor\alpha a_i\rfloor$ in $r$ modulo $q$ is exactly membership of $\{\alpha a_i/q\}$ in the half-open interval $[r/q,(r+1)/q)$ on the circle. The case $q=1$ is immediate. For $2\le q\le N$ let $\delta=1/(8N)$. Expand that interval at both ends by $\delta$ and convolve its indicator with the uniform probability on $[-\delta,\delta]$. This continuous function majorizes the original indicator, including endpoints. Contracting at both ends and applying the same convolution yields a minorant. Their means differ from $1/q$ by $2\delta$ in the respective directions. The Fourier coefficients at $k\ne0$ satisfy the common bound
$$
 C\min(q^{-1},|k|^{-1})\min(1,N/|k|).
$$
Indeed the first factor bounds the coefficient of an interval of length $1/q\mathbin{\pm}2\delta$, and the second bounds the normalized interval kernel. The Fourier series are absolutely summable. Uniformly in $2\le q\le N$,
$$
 \sum_{k\ge1}\min(q^{-1},k^{-1})\min(1,N/k)(1+q/k)^{1/6}
 \ll 1+\log(2N/q).
$$
For $k\le q$ the sum is bounded by $Cq^{-5/6}\sum_{k\le q} k^{-1/6}=O(1)$. From $q$ to $N$ it is harmonic, and for $k>N$ use $N\sum k^{-2}$. The factor $q^{-1}$ at the small harmonics is essential. Phases depending on the residue have modulus one, so the bound already holds for the maximum over all residues, with no union bound over $r$.

For a fixed block $J$ of length $s$, this gives an $L^6$ bound $C\sqrt s\log(2N)$ for the maximum absolute count discrepancy over residues at a fixed $q$; the mean error costs at most $2s\delta$. With the dyadic prefix maximum above the corresponding bound for all prefixes through $N$ is $C\sqrt N\log(2N)$.

## Simultaneous almost-sure bounds

At dyadic $N$, group moduli into $q\in[Q,2Q)$ for dyadic $Q\le N$, truncating at $N$. For prefixes, sum the sixth moments for at most $Q$ moduli and use Markov at threshold $\sqrt N Q^{1/6}(\log(2N))^{3/2}$. The probability per group is $O((\log(2N))^{-3})$. Summing the $O(\log N)$ groups and the dyadic $N$ is finite. Borel–Cantelli gives (2), passing to the next dyadic $N<2n$ and increasing the constant for finitely many early ranks.

For (1), consider the $N/s$ dyadic blocks of one length $s\le N$, together with one group of moduli. Their total sixth moments are at most $C Q (N/s)s^3(\log(2N))^6$. At threshold $N^{1/6}s^{1/3}Q^{1/6}(\log(2N))^2$, the exceptional probability is $O((\log(2N))^{-6})$. There are $O((\log N)^2)$ length and modulus groups, again summable over dyadic $N$. Every interval of $L$ consecutive ranks is a disjoint union of at most two such dyadic blocks of each size $s\le L$. Summing $s^{1/3}$ geometrically and enlarging $N$ to the next dyadic integer proves (1).

The Lean declarations below check the discrete no-collision argument for every rational slope and every order h. On any fixed finite list the floors at a real slope are also the floors at all sufficiently close slopes from the right, including rationals. The metric discrepancy estimates are mathematical derivations in this module documentation.
-/

@[expose] public section
namespace Erdos41.RoundedDilation

def image (p q x : Nat) := p*x/q

private theorem totals (p q : Nat) (xs : List Nat) :
    q*(xs.map (image p q)).sum+(xs.map (fun x => p*x%q)).sum=p*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := Nat.mod_add_div (p*x) q
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,image] at ih ⊢
    omega

private theorem errors (p q : Nat) (qpos : 0<q) (xs : List Nat) :
    (xs.map (fun x => p*x%q)).sum≤xs.length*(q-1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := Nat.mod_lt (p*x) qpos
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Equality of h rounded summands forces equality of the old integer sums
whenever the rational dilation p/q is at least h. -/
theorem reflect_sum (p q h : Nat) (qpos : 0<q) (hpos : 0<h) (slope : h*q≤p)
    (xs ys : List Nat) (lx : xs.length=h) (ly : ys.length=h)
    (equal : (xs.map (image p q)).sum=(ys.map (image p q)).sum) :
    xs.sum=ys.sum := by
  have ax := totals p q xs
  have ay := totals p q ys
  have ex := errors p q qpos xs
  have ey := errors p q qpos ys
  rw [lx] at ex
  rw [ly] at ey
  rw [equal] at ax
  have decomp : h*(q-1)+h=h*q := by
    have d : q-1+1=q := by omega
    have eq := congrArg (h*·) d
    simpa only [Nat.mul_add,Nat.mul_one] using eq
  have lift {a b : Nat} (less : a<b) : p*a+p≤p*b := by
    have le := Nat.mul_le_mul_left p (show a+1≤b by omega)
    simpa only [Nat.mul_add,Nat.mul_one] using le
  cases Nat.lt_trichotomy xs.sum ys.sum with
  | inl less => have step := lift less; omega
  | inr rest =>
    cases rest with
    | inl eq => exact eq
    | inr less => have step := lift less; omega

private theorem lift_list (f : Nat → Nat) (P : Nat → Prop) (xs : List Nat)
    (support : ∀x,x∈xs → ∃y,P y ∧ f y=x) :
    ∃ys : List Nat,(∀y,y∈ys → P y) ∧ ys.map f=xs := by
  induction xs with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy,eq⟩ := support x (by simp)
    obtain ⟨ys,hys,es⟩ := ih (fun u hu => support u (by simp [hu]))
    refine ⟨y::ys,?_,?_⟩
    · intro z hz
      cases List.mem_cons.mp hz with
      | inl same => exact same ▸ hy
      | inr rest => exact hys z rest
    · simp only [List.map_cons,eq,es]

def Ordinary (h : Nat) (P : Nat → Prop) : Prop :=
  ∀ xs ys : List Nat,(∀x,x∈xs → P x) → (∀x,x∈ys → P x) →
    xs.length=h → ys.length=h → xs.sum=ys.sum → xs.Perm ys

theorem ordinary (p q h : Nat) (qpos : 0<q) (hpos : 0<h) (slope : h*q≤p)
    (P : Nat → Prop) (unique : Ordinary h P) :
    Ordinary h (fun x => ∃y,P y ∧ image p q y=x) := by
  intro xs ys hx hy lx ly hs
  obtain ⟨us,hu,rfl⟩ := lift_list _ _ xs hx
  obtain ⟨vs,hv,rfl⟩ := lift_list _ _ ys hy
  rw [List.length_map] at lx ly
  exact (unique us vs hu hv lx ly (reflect_sum p q h qpos hpos slope us vs lx ly hs)).map _

theorem ordinary_three (p q : Nat) (qpos : 0<q) (slope : 3*q≤p)
    (P : Nat → Prop) (unique : ListTripleBridge.Unique P) :
    ListTripleBridge.Unique (fun x => ∃y,P y ∧ image p q y=x) :=
  ordinary p q 3 qpos (by decide) slope P unique

end Erdos41.RoundedDilation
#print axioms Erdos41.RoundedDilation.reflect_sum
#print axioms Erdos41.RoundedDilation.ordinary
#print axioms Erdos41.RoundedDilation.ordinary_three
