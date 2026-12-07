# Independent corrected replay

Companion to Q428-9134-CORRECTED-EXCLUSION.md and q428.cpp. The independent Python verifier reconstructs both authoritative transported rows, enumerates residual options by difference lookup and triple sum, permits shared anchors, and searches using set domains and integer bitsets. Run `python corrected_independent.py 0` and `python corrected_independent.py 1` (Python 3.13.5, NumPy 2.3.5). Both exit zero, no resource cutoff, exact stdout and exit lines in the two committed logs. This does not use the C++ verdict as an input. The two surviving zero-cell pairs and their 194 fully excluded two-cell extensions match the C++ result. The stronger valid total-common-point check in Python for distinct residual hosts does not weaken exhaustiveness. This is a conditional arithmetic proof, not Lean acceptance.

Exact executed source and log SHA256:

    d7eec3e2b7b42ca654eb8170520a2db44b3a7ae7221617c5a89d45f5a62bd5ce  corrected_independent.py
    14538b4e28b2a9641d868114c037eb72752fbf1a8bb70833f72eef120a74a28a  graph.py
    d890b241e4d17d3926b1b0be1696d61916172d2167230b900b571dcf0ffa95bc  independent-corrected-0.log
    92522a08f316184b4dad22470c778b993f336155567f1c22af784565d129ee36  independent-corrected-1.log
