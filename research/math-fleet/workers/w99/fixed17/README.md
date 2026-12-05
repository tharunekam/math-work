# Fixed prime 17 in the exponent-seven calculation

Starting with X = [17,23,137,547] at N = 3, the original W43 Strong guard closes a tree of 74,797 states, with 35,268 leaves and maximum depth 40. A separate pass using W43's unaccelerated arithmetic rechecked every cutoff and regenerated the ordered child list at every node. The 52,230-state alternative uses the modulus-1155 guard. The Strong tree uses the three-adic path bound and Mersenne tail already proved in SevenFixedStrong.sharpSound.

Unpack fixed17-replay.tar.gz into an empty directory. Run the following commands with Python 3 and its standard library.

    python run_strong.py --check 100 --output fixed17-strong
    python replay_strong.py
    python run_fixed.py --check 100 --output fixed17-full

The second command emits Fixed17Payload.lean, a direct hexadecimal literal for the archived W43 SharpFixedPacking decoder. The explicit varint tape has a final high sentinel. strong-replay.json gives the exact SHA-256 hashes. The archive includes the two original varint tapes and the complete Strong packed tape. For comparison, proof/W99Fixed17.lean gives a separate small base-checker certificate allowing the single remaining prefix [5,7,11]. The order in the checker is reversed, giving [11,7,5,17,23,137,547] at N = 12.

The original model, source attribution and data definitions are from math-work commit 95984cf19e2e7654163d313ff5c97a2a0fbfc29e, research/math-fleet/workers/w43/runs/20261204T2012Z-erdos1052-e7. The full Strong search and its independent arithmetic replay succeeded. A second scan applied the deterministic W43 boundary policy to all 74,797 rows. It retained 74,133 nodes, shortened 655 branches and required zero explicit cutoff overrides. The Lean candidate in W99FixedBoundary.lean and W99Fixed17Full.lean uses 1,893 source bytes. Run boundary17.py beside an extracted archive to reproduce the scan. The complete second global model replay also matched all 52,230 rows. A complete kernel receipt for the fixed-17 certificate remains outstanding. The exact catalog theorem remains open.
