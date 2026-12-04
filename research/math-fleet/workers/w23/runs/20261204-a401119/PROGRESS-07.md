# A401119: 80 distinct guarded declarations

Root independently decoded run47295181315's exact result. All67 declarations in packet05 compile without warnings, stderr or missing axiom reports. The union of the guarded names in run03 and run05 has exactly80 distinct entries. The explicit index and full raw evidence are under receipts/. No custom axiom/sorryAx is used by these declarations.

Verified new consequences include δ(2^k+1)=4 if gcd(n,k)=2; arithmetic admissibility where n/2 is odd and k<n; preservation of differential uniformity for multiplicatively inverse exponents; and a(n)≥2 for n≥4 with n mod4=2. The lower bound uses that every member of the inverse orbit is at least2^(n−1)−1, so its orbit is distinct from the Gold exponent5 orbit.

Primary-source audit: Gábor Nagy's CC0 project nagygp/kasami-apn-ab at a92ff580e68a328d65515a16041763bbcb67d1c6 proves the gcd=1 Kasami APN theorem. Its MCMCorollary requires kInv*k=nPrime*n+1, impossible if gcd(n,k)=2; its Walsh AB theorem additionally assumes n odd and uses the APN fourth moment. These precise hypotheses prevent direct reuse for our gcd2/even target. No external proof was imported or repurposed as a stronger result. A new algebraic lower-bound stage, attributed to the relevant Hertel2005 identity, is prepared for the next compiler check.

The full conjecture remains open. Distinct Gold orbit counting, other admissible families and arbitrary exponent exclusion remain separate gaps. No upstream root proof, disproof or PR is claimed.
