# Conditional factorial-moment charging after variable deletion

W39 generation 47. Scope: local progression admissibility, not the pointwise A154404 theorem or a counterexample.

## 1. Review of generation 46 and extension

A direct re-derivation of the generation-46 counting induction confirms its key inequality: if Z_U avoids hard events whose supports are contained in U, then P(Z_U) >= lambda_v P(Z_(U minus {v})) for every v in U. For an incident event, deleting D containing v leaves Z_(U minus D) measurable outside D, and the conditional probability bound applies to that larger avoidance event. The previous inequality is therefore valid without an independence assertion about the events themselves. Iteration is legitimate even when probabilities are initially unknown to be positive, since division is only by the stipulated positive lambda factors. This is a recovery-run derivation, not a separately tasked independent analytical review or Lean verification.

Here is a quantitative strengthening allowing some coordinates to be charged rather than forcing every event to be absent. Partition the events into hard events H and charged events J, with hard deletion inequalities exactly as in generation 46. Let Z be the avoidance of all hard events. For any event B measurable in a subset of the product variables and any deletion subset D (including empty), let b_(B,D) bound Pr(B | every fixed positive-probability assignment outside D). Then

    Pr(B | Z) <= min(1, b_(B,D) / prod_(v in D) lambda_v).

Indeed Z is contained in Z_(V minus D); the latter is measurable outside D. Thus Pr(B and Z) <= b_(B,D) Pr(Z_(V minus D)), while iterating the generation-46 inequality gives Pr(Z) >= prod_D lambda_v Pr(Z_(V minus D)) > 0. This proves the claim and allows minimization over deletion sets independently for every B. Deleting variables outside the support is unnecessary; for D empty one may use the pointwise bound 0 or 1.

For fixed integer r>=1 apply the bound to each intersection B_I of r distinct charged events. Let U_I be the minimum of these certified bounds. If

    sum_(I subset J, |I|=r) U_I < 1,                            (1)

some outcome in Z hits at most r-1 charged events. In fact, conditional on Z the expected binomial(X,r) is at most this sum, for X the number of charged hits. Markov's inequality gives the stronger quantitative lower bound

    Pr(Z and X<r) >= prod_V lambda_v * (1 - sum_I U_I).

The empty sum when |J|<r is zero. One may use nonnegative weights w_I instead of the unit weights if every outcome with X>=r has sum_(I contained in its hit set) w_I >=1; the same pointwise union/expectation proof applies. The r=1 form is conditional first-moment charging; taking no hard events and r=3-h includes the earlier generation-31 first moment after using sum Pr(A)<r instead, but the higher factorial moment is a different sufficient test, not uniformly stronger. For the first moment bound E(X)<r, use the individual conditional bounds and divide their sum by r. One can take the better of these two bounds. This does not assert conditional independence of charged events.

## 2. Fibonacci specialization: compatible intersection tuples

Retain the exact period, allowed multiplier, parity, core unit, free-prime projection, and zero-residue treatment from generation 31/46. Let h<=2 be the core hit count. Use the hard events to obtain Z, and set r=3-h for the charged odd nonzero coordinates. Each charged coordinate p has a set T_p of at most c_p compatible unit tuples on its effective prime-power projections (c_p<=2, with the earlier sharper one-hit criteria as applicable). The tuple set can be computed exactly if feasible.

For I of charged coordinates and D contained in the union of their free supports, fix any outside-D assignment. For each variable ell in D let a_ell be the maximum exponent required by any coordinate of I. A combination of one tuple per coordinate of I either is incompatible, or fixes a unique projected value at exponent a_ell for every ell in D. Incompatibility includes conflicts with the fixed outside assignment and disagreement of projections at unequal precision. Distinct compatible combinations correspond to distinct assignments at the maximum precision, because all original tuple entries are determined by that assignment and the fixed outside values. Therefore the conditional intersection probability is exactly the number of compatible combinations divided by prod_(ell in D) N_(ell,a_ell), where N is the uniform core-unit fiber size. Maximizing the numerator over outside assignments is a valid b_(B_I,D); the coarser bound min(1,prod_(p in I)c_p / prod N) is also valid. In particular incompatible tuple sets may make the bound zero even when the single-event marginals are large. This works for arbitrary effective prime powers, not just squarefree periods.

If either conditional moment test passes, there exists an allowed unit lift with at most two total odd hits. Extend to the full pair-period lcm to avoid zero-residue odd coordinates as in generation31, retain opposite Fibonacci parity, and invoke the prior two-odd-coordinate even Catalan construction and Dirichlet theorem. This gives infinitely many represented positive members of the progression, not pointwise positivity.

## 3. Exact 34-prime connected example

The supplied certificate defines a specific odd residue R modulo twice the product M of 34 distinct odd primes. Use m=6, L=12, u0=1. All nonzero target residues and exact Fibonacci periods are verified. The free unit variables are 5,7,11,13,17,19. The four charged coordinates p=5,11,31,61 have respective periods 20,10,30,60; assign the residues so that their unique hits are at u mod 5 = 1,2,3,4 respectively. Exactly one charge occurs for every allowed unit lift; full avoidance is impossible in this fixed fiber.

The hard unary coordinates for each leaf ell are the first h_ell distinct classes, with (ell,h_ell) = (7,4),(11,4),(13,5),(17,5),(19,7). One additional hard coordinate per leaf has support {5,ell}; its forbidden tuple is (1,ell-1). The complete prime list, periods, residues and CRT representative are in primary.json. In particular all these events are connected in the free-support graph.

Take lambda_5=1/2 and lambda_ell=(ell-2-h_ell)/(ell-1). Every leaf's hard deletion cost is at most (h_ell+1)/(ell-1), using D={ell}; at the hub use both variables for each pair event. Its cost is exactly 47/120 < 1/2. All pairwise intersections of charged events are empty, hence the r=2 factorial test certifies at most one hit (stronger than required for the Catalan construction). The unconditional expected number of hits across the entire connected family is 9509/2880 > 3; neither the generation31 global first-moment test nor the generation32 component first-moment test with this fixed fiber certifies two hits. The generation46 all-event zero-hit conclusion is impossible in this fiber. This is a strict comparison of these specific tests, not a claim that alternative hub choices or earlier more refined procedures cannot solve the wheel.

There are 829440 allowed unit assignments and 33492 avoid all hard constraints, with exactly one charged hit in each. The exact avoidance fraction is 2791/69120, while the generation46 lower bound is 25/3456. The full residue is R=41629955966729469727571204785383801759463536377321993906975062118462795485050759005476166295543 modulo M=70251790280678724642694070741015639726724132211822770368354721492124338273007529877688517429030. Arbitrary additional odd zero-residue primes may be appended by CRT without affecting this argument; prime powers are also permitted. No primality testing of an actual target residual is claimed.

## 4. Reproduction and limitations

Run node primary.mjs and node cross.mjs. The first reconstructs local Fibonacci tables by recurrence, verifies all prime divisors by trial division and exact periods by first return, checks the local capacity and exact rational budgets and constructs the full CRT residue. The second independently verifies primality by sieve-derived trial divisors, periods by fast doubling and proper divisors, then exhausts all allowed units in the full period and compares every marginal, charge intersection, and hard-avoidance count. Both executed sources and outputs are archived. The primary CRT loop is deliberately elementary. The exact numerical example is a regression and illustration, not proof of the unbounded abstract theorem (proved above).

Dependencies and credit: generation31 conditional fibers, generation32 component fibers, generation46 variable deletion and its Local Cut Lemma attribution to Anton Bernshteyn (https://arxiv.org/abs/1601.05481); prior W39 Catalan-support results and Erdős–Graham–Ruzsa–Straus/Han Yu references. No independent analytical review of the new extension and no Lean verification. Original universal theorem unresolved, no upstream submission. Next: test exact compatible triple intersections in restricted wheel families where the first moment and full avoidance are both insufficient.
