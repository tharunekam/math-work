# Finite lookahead tables and causal cut selectors

This note sharpens the interface to the accepted Erdős 591 development, credited to @aliuyar1234, upstream commit `618a8ba165fb9d0097808c5bf546444d1790f289`. It is a mathematical reuse plan. The displayed specialization is not yet compiled in an imported 591 module.

## 1. A concrete simultaneous-observation lemma

The existing theorem `Erdos591Proof.LabelledGame.predictFiniteHistory` accepts any finite-valued function of a completed residual game's full recorded history. Therefore finitely many observations can be predicted together by using their dependent product as the color type. A direct specialization is:

```lean
theorem predictFiniteHistoryFamily
    {A I : Type} {C : I → Type}
    [Finite I] [∀ i, Finite (C i)]
    (t : LabelledGame A) (P : A → Prop)
    (obs : (i : I) → List ℕ → A → C i)
    (f : ℕ → ℕ) (h : (t.score P).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ c : (i : I) → C i,
      ((recordHistory t []).score
        (fun z => P z.2 ∧ (fun i => obs i z.1 z.2) = c)).outcome
          (f ∘ g) true :=
  predictFiniteHistory t P (fun past a i => obs i past a) f h
```

The proof is exactly the generic theorem applied to a finite dependent function type. No bound on the length of the terminal history or on a selected cut's numerical index appears. Each observation may inspect arbitrarily late parts of the one completed residual play.

The useful interpretation is an advance commitment to an observation table. If a later construction will choose one of finitely many external contexts `i : I`, freeze all corresponding observations now. The later context choice then reads an entry of the already fixed table. A suitable entry type is `Option (Fin 3)`: absent cuts give `none`, and present cuts give their closing height. The existence flag must be retained when some contexts may request nonexistent cuts.

Other currently winning residual games survive the subsequence refinement by `PairGame.outcomeSubsequence`. This preserves winningness, not a prescribed equality of colors or identical future Architect responses across those games. Independent residual predictions may yield incompatible constant tuples.

## 2. An agreed selector that is stable under projection-preserving gluing

Fix a finite family of pairs of local marked-cut ranks `(r_e, s_e)`, with `r_e < s_e`, before selecting shared numerical labels. For a completed residual history, enumerate that game's marked leaves in order; select ranks r_e and s_e, and record their LCA height or `none` if either is absent. This is a total finite-valued terminal statistic even if the selected ranks are large. More generally the ranks may be functions of this same terminal history, provided those functions have already been fixed.

If a later gluing preserves the game's ordered marked-leaf projection and embeds its selected leaves into the host tree while preserving LCA heights, then the selector is stable: insertion of leaves marked only in the other game does not change the r_e-th and s_e-th elements of this game's projection, and the recorded height is unchanged. This preservation assertion is immediate from the projection equation and the LCA-preserving embedding hypothesis. It does not construct that embedding.

For shared cuts, an external context should specify a rank pair in each game, together with the proposed identifications of their endpoints. The two independently predicted height entries must agree. At height three, this means the endpoints are in different outer blocks in both games, in the same outer but different inner blocks in both, or in the same inner block in both. All currently pending intervals need corresponding closing-height information, not only the chosen pivot's ancestry.

The exact causal commitment point is before the Builder chooses a common slot/index or numerical maximum whose interpretation commits both games to those identifications. At that point the selectors must already be functions of one residual history and the fixed external parameter. A selector described instead as whichever cut a different, later pair-game decision will eventually choose is not yet an input to the one-game prediction theorem. A finite family of all possible external choices can repair this; a coupled selector with no such agreed description requires a new argument.

## 3. What the bounded pivot counterexample actually shows

For each k, take positive nested marked profiles

- `L = [[k+1]]`,
- `M = [[k,0]]`,
- `H = [[k],[0]]`.

All have k+2 leaves. Through cut rank k, their outer/inner pivot indices and prefix masses are identical. Their next boundary nevertheless has height 1, 2, or 3 respectively. `W19LookaheadLimits.lean` states this for every observed rank i ≤ k and refutes a universal next-height function of that pivot-prefix code alone. Its verification is pending.

This is not an impossibility theorem for full-terminal-history prediction. The next boundary itself is finite-valued and can be added to the color. It shows exactly why a finite prefix statistic must be augmented with the relevant closing-height observations; prefix localization does not compute them automatically.

The stronger arbitrary-pair-profile obstruction found by the frontier teammate also uses only heights 1 and 2 on the second owners. Fixing all superblock ancestry is therefore insufficient. The common first-owner pattern is `(1,2,3,2,1)`, the AB and BC second-owner patterns are `(1,1,1,1)`, and the AC pattern is `(2,1,1,2)`. Its checked finite-model impossibility establishes that a table-selection argument must exploit coherence from the one winning strategy. It cannot accept an arbitrary collection of separately valid pair profiles.

## 4. Remaining construction obligation

The next useful theorem is a coherent-selector lemma: from a causally valid residual state and its finite observation tables, choose shared cut identifications whose predicted interval heights agree and whose event order respects both pair clocks. Then prove that the chosen prefix extension preserves the same one-history selector interpretation for the remaining intervals.

The finite-product prediction theorem supplies the tables. The bounded pivot arithmetic supplies useful finite external choice spaces. The asymmetric finite obstruction shows why the coherent-selector step is a substantive mathematical condition. Neither table finiteness nor local capacity counting proves it by itself.
