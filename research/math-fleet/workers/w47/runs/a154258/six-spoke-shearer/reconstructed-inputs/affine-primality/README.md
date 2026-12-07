# Elementary elliptic primality criterion for the two Lucas factors

The 226- and 318-digit factors admit complete chains in which every elliptic link satisfies (q−1)² > 4n. For a prime divisor p ≤ √n the short Weierstrass curve over F_p has at most 2p+1 points, since every affine x has at most two square roots for y. A nonzero point killed by a certified prime q forces q ≤ 2p+1 by Lagrange. These conditions exclude all such p. Each affine addition in the supplied replay uses a checked unit denominator or the point at infinity.

Run `node verify-strong-chain.js strong-226.json strong-318.json`. Both chains passed independent integer replay. The companion ElementaryEC.lean is a candidate for the general argument. Its pinned kernel check and a Lean bridge to scalar replay are outstanding. The publication root is conditional, and no upstream solution is claimed here.
