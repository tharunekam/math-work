# Independent review: the registered matching transform on its half-plane

Reviewer: root, independent of the implementation agent. December 3, 2026 UTC.
Source SHA-256: `17801bcae2ff41b678de02e8b36b435f0de4f128c1d6d4686ae644786ec90e47`.
Dependency CostBounds SHA-256: `30c317a410238980ca92ec2f2bad369750414694fd4da2952e3cea380a0960f1`.
Registered statement SHA-256: `57d864ceb55054f81c846e7d957925b4c8e19219d004b0e13e995eeef2cb9c63`.

For positive k with k≤m,n, the cost bounds imply
`Re(z)*minCost - total ≤ (max(Re(z),0)*k/(m*n)-1)*total`.
The right coefficient is strictly negative when `Re(z)<m*n/k`.
Taking the norm of the complex exponential therefore yields an integrable
product of one-dimensional exponential tails on the exact nonnegative orthant.
The use of max(Re(z),0) handles negative tilts without reversing an inequality.
The proof establishes measurability through the independently checked continuity
of the finite minimum. Restricted product measures agree with the nested function
space volume used in the original statement.

The weighted measure is defined with density exp(-total) on that orthant. Its
complexMGF equals the registered integral directly by the withDensity integral
identity. Normalization is unnecessary for the Mathlib analyticity theorem:
integrability of every real tilt below m*n/k places this open interval inside
the interior of the integrability set. Thus analyticOnNhd and continuity hold
on the entire stated half-plane, not merely on a real interval.

The final Lean invocation exited zero and its three declaration audits contain
exactly propext, Classical.choice, and Quot.sound. Neither this source nor the
previous helper uses the open main theorem. The product-measure technique is
credited to the prior public k=1 reduction, PR172896.

Review result: pass for integrability, analyticity and continuity of the exact
registered integral. These prerequisites do not establish zero-freeness. No
official main-target verdict or upstream merge is asserted.
