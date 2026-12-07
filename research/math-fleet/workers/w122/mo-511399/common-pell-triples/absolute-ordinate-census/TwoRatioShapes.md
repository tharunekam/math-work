# Two ratios determine each marked pair on twelve five-input charts

Fix any two positive input values on any of the twelve five-input curves in [the source ledger](TwoInputOrdinateRatios.md). Their input ratio and positive ordinate ratio determine the entire primitive coefficient triple uniquely, together with both absolute inputs. This strengthens the result for prescribed absolute inputs. There are 120 cases, and the reconstruction tests 2512242 possible middle coefficients, permits every common rescaling and returns precisely the original pair each time.

To see why this is a finite question, reduce the input ratio to coprime integers \(s<t\). Write the actual inputs as \(hs,ht\) and the raw coefficients as \((A,B,C)=(ha,hb,hc)\). Use the [two-input coefficient bounds](TwoInputOrdinateRatios.md) at \(s,t\), without any primitivity restriction on the raw triple. Its gcd gives back \(h\) exactly and hence recovers the primitive chart. With reduced ordinate ratio \(m/n\) and \(\Delta=n^2t^3-m^2s^3>0\), the least-coefficient comparison gives \(A<3n^2t^2(t-s)/(s\Delta)\): this follows by factoring the positive difference of cubes in \(t-(m/n)^{2/3}s\).

## The global realizations of 5254 distinct pairs of ratios

The absolute ordinate calculation supplies 5042 primitive charts with at least two positive ordinates through 100000. The two-point signatures from those input lists comprise 5278 marked pairs, or 5254 distinct pairs of reduced ratios. Across every positive primitive chart of any coefficient heights, 5206 signatures have a unique normalized marked pair and 48 have exactly two. The latter count includes destinations with larger absolute inputs and ordinates.

Direct reconstruction checks 30187720 middle coefficients across all the source pairs and yields 8822 raw scaling identities. Of these 5350 correspond to genuine pairs of squares. The other implementation divides the two divisor factors by their common fixed gcd; it uses congruence progressions or divisor enumeration for each reduced equation. The two implementations agree on each raw count and each proper replacement. Of the 72 proper replacements counted by source, 24 distinct destination models are absent from the original 5042. Every one of these 24 has precisely its two starting marks at all heights.

For example \((67,253,1822)\) at inputs \(2,6\) also yields \((107,2591,120691349)\) at inputs \(1,3\) with ordinates \(5812560,30105712\). The signature of \((159,749,1082)\) at \(1,4\) gives \((120,4331,749999)\) at \(1,4\) with ordinates \(627000,4999995\).

Run `node verify-two-ratio-shapes.mjs` next to the receipt to rebuild all source charts, both finite reconstructions and the 24 unrestricted input classifications.
