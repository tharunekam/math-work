# Eight-term Mann fibers give the entire torsion observer classification

Let \(A,B,V\) be any complex roots of unity, and \(\omega\) a primitive cube root. Assume
\[
 A+A^{-1}-B-B^{-1}+(\omega-\omega^{-1})(V-V^{-1})=0.
\]
Then \((AB)^3=1\) or \(A^3=B^3\). There is no initial common-order bound. The proof below avoids choosing a minimal-relation partition, taking a rank, or constructing a cocharacter. Its only root-of-unity input is the standard length-eight Mann bound, with the direct proof and Lean source in MannShort.lean and MannBlocks.lean on the W50 evidence branch at 7f7fdae6732f02a06d6051ec472ecd62c8919073.

Expand the displayed equation into eight terms, retaining the signs as rational coefficients. In any minimal vanishing block the 210th powers of every participating root coincide, by Mann. Therefore the weighted sum within **every** 210th-power fiber vanishes, including fibers which contain more than one minimal block. Since \(\omega^{210}=1\), the only possible tags are \(A^{\pm210},B^{\pm210},V^{\pm210}\).

If every tag equals its inverse then \(A,B,V\in\mu_{420}\). The split-prime certificate in proof.md, at 221311b0b42db7463221d5e3622f53422a02d2ff, excludes every pair of indices outside the two claimed alternatives. Otherwise choose an occupied tag \(t\ne t^{-1}\), and inspect the vanishing fibers at \(t,t^{-1}\). At the first tag let \(u\) be \(A\) or \(A^{-1}\) if present, zero otherwise; define \(v\) from \(B\) the same way. Write \(w\) for \(V\), \(-V^{-1}\), or zero according to which sine orientation is present. At the second tag write \(u',v'\) for the reciprocals of the nonzero selections, zero for missing selections, and \(w'\) for the reciprocal of \(w\) when nonzero. The sine contribution at the second tag has the opposite sign. Writing \(s=\omega-\omega^{-1}\), so \(s^2=-3\), the equations are
\[
       u-v=-sw,\qquad u'-v'=sw',\qquad
       (u-v)(u'-v')=3ww'.
\]
If exactly one of \(u,v\) were present the left side would be 1, while the right side is 0 or 3. If both were absent the nonempty tag would give \(0=3\). Thus \(u,v\ne0\). When \(w=0\) the first equation gives \(u=v\). Otherwise \(u'=u^{-1},v'=v^{-1},ww'=1\), so \((u-v)^2=-3uv\). Consequently \(u^2+uv+v^2=0\) and \(u^3=v^3\). The two orientations of each selected original variable give either \(A^3=B^3\) or \((AB)^3=1\). This argument is valid algebraically in characteristic zero, and does not rely on numerical comparisons of complex angles.

ObserverFrequencies.lean proves the two-fiber algebra and gives the independent full moving-Laurent-cocharacter implication. ModularObservers.lean handles the small-order case and the reduction from characteristic zero to the explicit prime. AllTorsionObservers.lean combines both through Mann.vanishing_fibers; its common denominator \(n\), a multiple of three, is arbitrary and comes only from the finite input tuple. These sources require separate successful stock checks before a kernel-verified claim.
