# Five velocity classes at a large primitive minimum

A nonconstant one-dimensional family of the ordinary and exceptional moments with **exactly five distinct positive velocities** cannot have primitive minimum at least 12. Primitive velocities are obtained by dividing by their common gcd. There is no limit on multiplicity, offset, fixed bases, or parameter height. This is a necessary condition on moving families in @kamijyojapan's registered adjacent-support problem. Earlier moment work is due to @RoaringRagnar, @YizhiJiao and @jknollm. The two registered residuals and isolated numerical equalities remain open.

### Three restrictions on the numerical semigroup

Let \(S\) be the five velocities. An atom is a velocity which is not a sum of smaller positive velocities. Let \(a<b\) be the first two atoms when \(a>1\); primitivity ensures that \(b\) exists. Three properties follow from the [lower-order coefficient obstructions](PrimitiveVelocityBound.md) and the [four-class test](FiveSmallSpeeds.md).

1. Each nonempty proper subset \(G\subset S\) must have a positive degree \(g\le4\max G\) represented both by \(G\) and by a sum which uses an outside class.
2. In particular for a singleton \(s\), some \(m s,\ 1\le m\le4\), is a sum of other speeds: delete copies of \(s\) from an outside representation. If \(s=a\), the sum uses at most three terms, since every other speed exceeds \(a\).
3. For every pair of distinct atoms their sum has an alternative representation in \(S\). If its only factorization into atoms is the pair itself, the pair sum must be an actual velocity. Indeed, substituting factorizations into the alternative representation can only regroup those two atoms.

It follows that \(a+b\) is a velocity: smaller speeds before \(b\) are multiples of \(a\), and a term strictly larger than \(b\) cannot be used with a further positive term in a sum of \(a+b\). Thus there are at most four atoms.

### Two atoms

Assume \(a\ge8\). With only the two atoms \(a,b\) we have \(\gcd(a,b)=1\). A sum representing \(m a\) for \(m\le4\) cannot contain a \(b\) in its atomic expansion: its number of \(b\)'s would be at least \(a\), giving degree at least \(ab>4a\). Therefore some actual proper multiple \(k a\) with \(2\le k\le4\) is needed. Similarly a proper multiple \(l b,\ 2\le l\le4\), is needed. They are distinct and exhaust the spare classes. Apply property 1 to the two pure \(a\)-classes: the outside atomic expansion includes a positive multiple of \(a\) copies of \(b\), so \(ab\le4ka\). The other axis gives \(ab\le4lb\). The shape must be
\[
 \{a,b,a+b,k a,l b\},\quad 8\le a<b\le16,\quad
 2\le k,l\le4,\quad b\le4k,\ a\le4l .
\]

### Three atoms

Write the atoms \(a<b<c\). The sum \(a+c\) either is an actual composite speed or has an alternative factorization using only \(b\). An alternative cannot use \(a\) or \(c\) because subtracting that atom would decompose the other. Likewise \(b+c\) must be a speed or a multiple of \(a\). Besides \(a+b\) only one composite slot is free, so at least one of \(c=n b-a\) and \(c=m a-b\) holds. Either representation gives \(\gcd(a,b)=1\).

If only \(c=n b-a\) holds, the remaining composite is \(b+c\). Every speed other than \(a\) has strictly positive \(b\)-coordinate in the displayed representation and \(a\)-coordinate at least \(-1\). An outside sum for \(j a,\ j\le4\), uses at most three marks, its total positive \(b\)-coordinate is divisible by \(a\), and therefore \(ab\le(4+3)a\), impossible. If only \(c=m a-b\) holds, the remaining composite is \(a+c\). In an outside representation of \(j b\), only \(c,a+c\) have negative \(b\)-coordinate. At most three such marks can occur since each exceeds \(b\). The positive \(a\)-coordinate is divisible by \(b\), giving \(a\le7\).

If both relations hold there is one spare composite \(d\). In a representation of \(j a\), expand all terms into atoms. In the coordinates \(c=n b-a\), at most three atoms \(c\) can occur by degree. The same argument forces the total \(b\)-coordinate to be zero; thus an actual outside pure multiple \(d\) of \(a\) is necessary and \(d\le4a\). At the other axis the other representation similarly forces \(b\mid d\). But \(ab\mid d\) and \(ab>4a\). Hence three atoms are impossible when \(a\ge8\).

### Four atoms

Let \(a<b<c<d\) be the atoms. The only composite is \(a+b\). Thus \(a+c=n b\): an atom larger than \(c\) cannot contribute to \(a+c\) with any other atom. Also \(a+d=y b+z c\) for some \(y,z\ge0\). In particular \(\gcd(a,b)=1\). In the coordinates \(c=n b-a,\ d=(y+nz)b-(z+1)a\), all non-\(a\) speeds have positive \(b\)-coordinate. An outside sum for \(m a,\ m\le4\), has at most three terms and a total \(b\)-coordinate divisible by \(a\).

If it uses no \(d\), this gives \(b\le7\). With one \(d\), we have \(zc\le d+a\le5a\), so \(z\le4\), and at most two other terms have negative \(a\)-coordinate \(-1\). Thus \(b\le4+5+2=11\). With two \(d\)'s, \(d\le2a\) gives \(z\le2\) and \(b\le4+2\cdot3+1=11\). With three, \(3d=4a\), \(z\le2\), and \(b\le4+3\cdot3=13\). In every case for \(a\ge8\) we have \(b\le13,\ d\le4a\). For \(a\ge12\) the sole possibility is \(a=12,b=13,d=16,c=14\). Its atom pair \(13+14=27\) has no alternative in \(\{12,13,14,16,25\}\). Thus at primitive minimum 12 or higher only the two-atom cases remain.

### Exact spectra and coefficient replay

The [small geometric enumerator](verify-five-large-geometry.cjs) examines the displayed finite two- and four-atom ranges, checks each atom condition by capped factorization counts, and independently checks all proper subsets with arrays of ordinary integers. For \(a\ge12\) the seven spectra are
\[
\begin{gathered}
(12,13,25,39,48),\ (12,13,25,48,52),\
(13,14,27,52,56),\ (13,15,28,52,60),\\
(13,16,29,52,64),\ (14,15,29,56,60),\ (15,16,31,60,64).
\end{gathered}
\]
The earlier universal determinant bound \(s_5\le256\) also permits a different [numerical-semigroup enumeration](verify-five-structure.cjs). It begins with \(a,b,a+b\). Let \(c\) be the least remaining speed outside \(\langle a,b\rangle\) if there is one. If \(a+c\notin\langle a,b\rangle\), the last slot must be \(a+c\). Otherwise choose the last speed \(d\); if it lies outside \(\langle a,b,c\rangle\), it must satisfy \(a+d\in\langle a,b,c\rangle\). The same alternative-representation argument justifies each step. BigInt bitsets then check every proper subset. Both generators return the same spectra.

The [12-column coefficient verifier](verify-five-spectrum.cjs) tests through \(4s_5\) on all rational phases \(\rho=i/s\) in primitive units, using the floor normalization and high-word lifting proved in [the four-speed certificate](FiveSmallSpeeds.md). It has one fixed mask and five independently variable moving masks per side; no offsets shared across classes are forbidden. Each rejected row has either an immediately impossible valuation or a verified linear combination of original rows with incompatible right side. Direct validation covers 3,000 modular parity projections, 33,584 independent integer subset coefficients and 16,792 high-word column predictions. For primitive minimum 12 the [complete spectrum summary](five-large-twelve-check.json) has 920 phases, 121,958 modular systems, maximum frontier 384, and highest closing precision 18 bits.
