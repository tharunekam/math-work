# Two weight-cap regions kernel verified

Run: https://github.com/tharunekam/math-work/actions/runs/47284922634
Evidence: `b8e61b12d8915885000f01c46c602f9e6fabefa2`.

VegaCap.lean exited 0 and all fifteen audited declarations have only propext, Classical.choice, Quot.sound. It proves a strict pair-energy certificate under max weight <=1/15, and another under the coordinate cap [1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1]/61. Both follow from the exact 41-edge polynomial and monotonicity. Full source SHA256: `0990ccddeebb63ac9a608b40939e72dcd343c57fabef87a9ad094614a3dece41`.

The four complement helpers also passed. The expanded Structure file failed because the tactic location list after `at` was placed on an invalid continuation line. Its degree-cell result is not accepted at this commit. The already verified eight initial Structure declarations retain their earlier receipt at run47282852178.

The full claimed theorem remains unverified with one sorry. No official OMA acceptance or publication readiness is asserted.
