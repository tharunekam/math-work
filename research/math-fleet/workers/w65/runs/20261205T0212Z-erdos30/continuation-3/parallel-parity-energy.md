# A phase-independent signed-energy obstruction for four Bose charts

Parallel W65 research, based on worker commit d2f680e7ebbfe02470372ce4e52d0bfab243a41a, generation 3. This is an ordinary proof, not yet Lean checked. It does not use or rerun the hosted finite-search trials. It concerns two independently translated copies of each of D and 5D, including adaptive choices of all retained subsets.

## Abstract difference-color identity

Let G be the cyclic group of odd order V=q²−1, H its subgroup of order q−1, and let D,E be q-element relative difference sets: every r in G\H is represented exactly once by an ordered pair of distinct labels of each set; no nonzero element of H is represented. In particular this holds for the Bose D and E=5D when q=2^e, e odd. For arbitrary two-colorings f:D→{−1,1}, g:E→{−1,1}, put F=∑_D f, J=∑_E g. For r in G\H let A(r)=f(d)f(d′), B(r)=g(e)g(e′), where d−d′=e−e′=r. Let C(t)=|D∩(t+E)| and K(t)=∑_{d−e=t} f(d)g(e).

Write M for the number of *unoriented* nonzero residue classes {r,−r} for which both ordered pairs are monochromatic in their respective colorings (A=B=1). Then exactly

    8M = F² + J² − 3q + ∑_{t∈G} K(t)².

Proof: 8M=∑_{r∈G\H}(1+A(r))(1+B(r)); each unoriented class has two orientations because V is odd. The constant sum is q(q−1); the linear sums are F²−q and J²−q. The remaining product sum is ∑_t K(t)²−q²: expand the squares; the q² diagonal terms contribute one each, and off-diagonal terms correspond bijectively to d−d′=e−e′=r outside H. Adding proves the identity. The exact formula is independent of any physical cut or phase.

Since K(t) is the sum of C(t) signs, K(t)²≥1 whenever C(t) is odd. In the quintic Gold family the earlier rich-fiber calculation gives C(t)≤3 and # {t:C(t)=3}=(q−2)²/6. Counting all matches and ordered pairs of distinct matches gives ∑ C=q² and ∑ C(C−1)=q(q−1). Thus # {C=2}=(3q−4)/2, # {C=1}=q²/2−q+2, and the odd-fiber count is (2q²−5q+8)/3. In particular

    M ≥ (q²−7q+4)/12 + (F²+J²)/8.                     (1)

This bound holds even if the colors are chosen adversarially and with knowledge of all four phases. It establishes that asymptotically at least one sixth of the (unoriented) available residue differences are simultaneously monochromatic. This is a stronger structural statement than counting the individual same-color pairs alone: balanced colorings could pass that latter count with no simultaneous pairs at all.

## Passage to genuine integer Sidon distances

Consider four disjoint retained pieces, each contained in an arbitrary interval of at most V consecutive integer sites. Two pieces use residues in independent translates of D, two in independent translates of E. They may be ordered arbitrarily; no phase relation is imposed. Their disjoint union is integer Sidon. Normalize the labels of each piece by subtracting its own chart translation modulo V. If a typed label occurs in both pieces of its type, the signed difference of its physical representatives is in a fixed residue class and an interval of at most 2V−1 sites (the two pieces can be far apart). There are at most two possible signed differences in that class. Since the physical pairs for distinct common labels are distinct and all nonzero directed differences of a Sidon set are unique, at most two labels per type are common. There are no duplicate labels within an individual piece. Remove at most four duplicate occurrences to give one representative of each retained typed label.

Let h count omitted labels across the two q-element base sets. Give each represented label the color of its retained piece (one of two per type), and extend arbitrarily to all omitted labels. For each omitted label at most q−1 unoriented residue differences use it. Thus at least

    max(0, (q²−7q+4)/12 − (q−1)h)

unoriented classes counted in (1) have all four endpoints present. The two monochromatic pairs occur inside single pieces of their respective types. Their absolute integer lengths must be distinct, and modulo V each is either r or V−r for the canonical 1≤r<V/2. Since each length is at most V−1, they must have complementary lengths r and V−r. Therefore every such class forces one long (strictly greater than V/2) within-piece difference, and the forced long differences are all distinct. In fact each comes with a distinct short within-piece difference in the opposite type, and the two lengths sum to V.

Consequently any such ruler using 2q−o(q) marks has at least (1/12−o(1))q² complementary pairs of within-piece lengths, **for every choice of the four independent phases**. This is a constraint on genuine ordinary distances, not on a relaxation. No claim is made that complementary lengths are forbidden by Sidonicity.

As a special obstruction, if every piece lies in an interval of at most floor(V/2)+1 sites, all within-piece lengths are <V/2 and the complementary pairs are impossible. It follows that h≥(q²−7q+4)/(12(q−1)), and the total size is at most

    2q − (q²−7q+4)/(12(q−1)) + 4 = (23/12)q+O(1).

This special bound needs no assumptions on the placement, order or translations of the four shorter pieces. It does not cover full-period windows.

## Consequence at the natural square target

For the original four consecutive windows of W=(q+2)² sites, first discard the final W−V=4q+5 sites of each window. A strip of s sites has at most 1+√(2s) Sidon marks by counting distinct positive differences, so this costs O(√q)=o(q) marks. The preceding argument then applies unchanged to the four remaining V-site pieces. A near-target packing (size 2q−o(q)) must have h=o(q), because there are at most four duplicate occurrences.

Moreover, such a packing is uniformly distributed across every fixed subdivision of the four windows. Here is a direct proof that does not assume uniformity of the chosen subsets. Split each remaining V-site piece into m consecutive bins of sizes differing by at most one, with m fixed. Let k_i and n_i denote the mark and site counts of the 4m bins. Set u=floor(q^(3/2)). For bin i, count its marks in each moving u-site integer interval, writing a_i(t) for the count. Summing over all integer t gives ∑_t a_i(t)=u k_i, with at most n_i+u−1 nonzero terms. Also

    ∑_i ∑_t a_i(t)² = u∑_i k_i + 2∑_{within-bin pairs, gap r<u}(u−r)
                      ≤ u∑_i k_i + u(u−1),

because all positive pair distances across bins are distinct. Cauchy–Schwarz therefore implies ∑_i k_i²/(n_i+u−1)≤1+o(1). Since n_i=(1/m+o(1))q², we obtain ∑_i (k_i/q)²≤1/m+o(1). The sum of k_i/q tends to 2, and the minimum square sum for this total across 4m bins is 1/m. Subtracting that minimum gives k_i/q→1/(2m) for every bin.

Consequently the total number of long within-piece differences (>V/2) is (1/8+o(1))q²: in each of the four windows the normalized unordered pair region 0≤x<y≤1, y−x>1/2 has area 1/8, and uniform fixed subdivisions give q²/4 times that area in each window by upper and lower Riemann sums. Removing the O(1) duplicated typed labels changes only O(q) pairs. Thus **at least 2/3−o(1) of all long within-piece differences in any asymptotically near-full four-phase packing must have a complementary short within-piece difference in the other base type**.

This gives a test for arbitrary independent phases, not only coherent phase pairs. It is necessary rather than sufficient. The known count of all long within-piece differences is still larger than this forced count; hence there is no contradiction at full-period length. A possible next step is a quantitative refinement using the sign energy localized in short cyclic difference intervals, or simultaneous constraints with between-window pairs that could reduce the admissible complementary capacity. The full lower bound, full upper bound, and exact Erdos30.erdos_30 remain open. Do not mark a proof ready or publish this as the root.

## Handoff

The generation-3 writer remains active and is archiving finite-search receipts. This independent branch does not modify its STATE, registry or worktree. The owner can cherry-pick this note if useful, then independently formalize the signed-energy identity and audit the ordinary-distance bridge. The pinned rich-fiber inputs are recorded in the parent W65 spectrum/rich-spectrum.md and all-phase-certificates/README.md. No private desk value is required or included.
