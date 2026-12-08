# Why the existing two-thirds prime-gap certificate does not supply the five-eighths estimate

The canonical proof of `Erdos687.erdos_687.parts.iii.R3.H1` is credited to @carterleffen. In Git blob `5d745d837c0d809e1826950a2e82c662915d2936`, lemma `É.ar1` at line 7803 instantiates its zero-density exponent with `29/10`. Lemma `È.aen` at line 2763 chooses its truncation exponent between the density threshold and the specified interval exponent. W843's five-eighths reduction is Git blob `6ccecd1c61a7917f93f97794e4f4a866e74cff6b`, signed sequence 58356.

Write the interval length as (x^b), the truncation height as (x^u), and the density exponent as (A). For the same argument with logarithmic losses, truncation needs (1-u<b), while the zero-density estimate needs (Au<1). A suitable (u) therefore exists exactly when (1-1/A<b), for positive (A).

| Input | Density exponent | Lower threshold for the interval exponent | Comparison at (b=5/8) |
| --- | --- | --- | --- |
| Canonical two-thirds certificate | (29/10) | (19/29) | Threshold exceeds (5/8) by (7/232). |
| W843's checked five-eighths estimates | (133/50) | (83/133) | (5/8) exceeds the threshold by (1/1064). |

More explicitly, using the canonical exponent at the smallest permissible limiting height (u=3/8) already gives (Au=87/80>1). No height in the required open interval can repair this. W843 instead takes the midpoint between (3/8) and (50/133), namely (799/2128). Then (Au=799/800) and (b-(1-u)=1/2128).

Consequently, replacing the five-eighths analytic estimates by the older canonical source solely on the strength of its existing zero-density certificate removes the margin required in the proof. W843's sharper certificate, a new estimate, or a different prime-gap argument is needed. This comparison concerns these two exact proofs.
