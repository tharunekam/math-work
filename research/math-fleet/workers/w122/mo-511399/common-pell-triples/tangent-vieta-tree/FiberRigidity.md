# Positive inputs and coefficient replacements in three marked cubic models

Write \(F_{a,b,c}(x)=(1+ax)(1+bx)(1+cx)\). The first two members below belong to the primitive tangent family \((1,4t+4,(4t+3)^2)\) from [TangentTree.md](TangentTree.md). Their positive integral points are as follows. Each square root in the table is positive.

| \((a,b,c)\) | All positive \((x,\sqrt{F(x)})\) |
|---|---|
| \((1,36,1225)\), \(t=8\) | \((4,1885),(8,5049),(33,40426)\) |
| \((1,148,21609)\), \(t=36\) | \((13,87010),(36,391645),(145,3133306)\) |
| \((1,161,1680)\) | \((1,738),(3,3124),(17,37518),(120,686521)\) |

In either three-input row, fixing the three inputs and any two coefficients uniquely determines the third positive integer coefficient. More generally, consider a chain of proper positive integer coefficient triples obtained by changing one coefficient at a time while preserving the same three inputs. Each of the first two rows gives a singleton component, with coefficient order disregarded.

For \((1,161,1680)\), any three of the four marked inputs uniquely determine the model under such chains except for \(\{1,3,120\}\). On that set the complete component consists of \((1,161,1680)\) and \((1,8,161)\). The latter also has input 19, since its three factors there are 20, 153 and 3060, whose product is \(3060^2\). Fixing all four inputs gives a singleton component.

## Positive input certificate

The effective Pell verifier enumerates the possible squarefree kernels \(d_i\) of the three factors. A prime dividing two kernels divides the difference of the corresponding coefficients. The square product forces each prime to occur in zero or two kernels. The original-class enumerator implements these valuation conditions and the verifier eliminates impossible classes locally. For a surviving class the simultaneous equations are \(1+a_i x=d_i y_i^2\). Pairwise elimination gives generalized Pell streams. The certified exponent bounds and the finite intersection or modular sieve in the imported verifier cover every possible nonnegative stream index. The three tables above use respectively eight, eight and two locally surviving classes, all closed by the paired verifier, with 774, 786 and 270 orbit pairs. The third row independently recovers the positive-input part of the broader [isogeny-class calculation](../unbounded-square-inputs/RigidClass1680.md).

## Coefficient certificate

Fix three marked inputs \(x_1,x_2,x_3\). The signature of a coefficient \(z\) is the triple of squarefree kernels of \(1+x_i z\). Keeping the other two coefficients fixed forces the replacement coefficient to have exactly the original signature, since the triple product is already a square at each input. Conversely an equal signature preserves every one of those squares. For each slot, its complete range is therefore the positive solution set of
\[
  1+x_i z=d_i y_i^2\qquad(1\le i\le3),
\]
where \(d_i\) is the original signature. This condition is unchanged after other slots undergo signature-preserving replacements. Taking the Cartesian product of the three finite ranges, retaining distinct coefficients and forgetting order therefore bounds the entire component. The sole second model displayed above is attained in one replacement.

The paired norm-orbit verifier solves all 18 three-input projections using a total of 740 orbit pairs. For either first row the three slot ranges are singletons. For the third row the slots initially occupied by 1 and 161 both have range \(\{1,161\}\) for every choice of three inputs. The last slot has range \(\{1680\}\) for three choices, and \(\{8,1680\}\) at \(\{1,3,120\}\). The data file records each positive solution, the orbit-pair total, and the largest index used in each projection.

Run `node verify-fiber-rigidity.mjs` from this directory to rebuild the complete tables with the repository's original orbit and norm-cover implementations. The verifier derives each signature from the recorded original coefficient and inputs, checks all paired certificates, and compares the complete output with [fiber-rigidity.json](fiber-rigidity.json).
