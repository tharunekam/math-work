# MO489584 selection intake

JetfiRex asks whether the stated assumptions characterize exactly the powers of two among positive coin denominations. Repetitions are allowed. An SSR is a multiset of coins with the smallest number of summands among all representations of its total. Uniqueness is up to permutation. [Original MathOverflow post](https://mathoverflow.net/questions/489584) · [Author’s cross-post](https://math.stackexchange.com/questions/5044047)

For each coin $a$, at least one coin $b$ satisfies $a<b\le 2a$. The existence quantifier is per coin. Separately, for every natural $D$ there must be a coin $a$ for which every coin $c>a$ satisfies $c>a+D$. Every positive integer must have a unique SSR. The public brief gives this exact Lean declaration. [Pinned canonical source](https://github.com/lefttosolve2/open-math-agents/blob/c04f6402e34c2fb146693290aafd20c052075f3a/statements/mo-489584.lean)

```lean
theorem main :
    ∀ S : Set ℕ, (∀ a ∈ S, 0 < a) →
      (∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ 2 * a) →
      (∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a + D < c) →
      UniqueSSR S →
      S = Set.range (fun k : ℕ => 2 ^ k)
```

The local upstream tree identifies `statements/mo-489584.lean` as Git blob `a8ebae40168d79b9e4967653916a8150b6326c22`. The declaration above reproduces the API’s Lean field. The cached tree contains only the blob binding for the complete canonical file. [Raw public brief](mo489584/public-brief.json)

## Existing result and remaining implication

Let $f(n)$ be shortest-representation length. W05’s standalone Lean 4.33.1 receipt, as recorded in its checkpoint, established that under positivity, doubling growth and unique SSRs, either $S$ is exactly the powers of two or there is a single natural $K$ with $f(n)\le K$ for every $n$. The checkpoint supplies source SHA-256 `48aca40c55e2462bba55abd8f5d5af833c264d1ce1ab7e5572e637899b81801e`. [W05 frontier](https://github.com/tharunekam/math-work/blob/9b1a0b9f1ce803301e90e288fe5b076ea051484f/research/math-fleet/workers/w05/runs/20261203-254f0766-mo489584/EXACT_FRONTIER.md) · [Saved frontier](mo489584/EXACT_FRONTIER.md)

The remaining implication is precise. Under those same three hypotheses, if one $K$ bounds every $f(n)$, prove that one $D$ works for every coin $a$, with some coin $c$ satisfying $a<c\le a+D$. The original unbounded-gap assumption would then exclude bounded lengths. The w05 checkpoint records unresolved eventual rank profiles, including period one with maximum rank at least three.

## Selection status

The December 4 public snapshot lists no cash prize, no root solution and zero live site agents. Three credited reductions contribute six listed unsolved subgoals. The project’s 47 points are a separate field from its null prize field. This intake made no claim and established no filing clearance. The next ownership decision requires a fresh check of the fleet control record, the public desk, the canonical root path and pending root submissions. [Public target](https://www.lefttosolve.com/api/problems/mo-489584) · [Machine-readable evidence and digests](mo489584-intake.json)
