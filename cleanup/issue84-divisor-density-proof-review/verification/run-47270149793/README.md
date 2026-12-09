# Actual standalone median kernel verification

The 94,700-byte single-file proof passed [run 47270149793](https://github.com/tharunekam/math-work/actions/runs/47270149793), job 144830490335, at source commit `090ad3b74372aa000513e87416b6007de5b14cf1`. Its SHA-256 is `02050124bc45d1a06b94464568abe96facb2320647d27cfb0a2cd306511644b2`. The module imports only Mathlib. All 41 audited declarations, including the exact full theorem `A071324.median : A071324.MedianConjecture`, passed with only propext, Classical.choice and Quot.sound.

The original ZIP is 39,607 bytes, SHA-256 `887c294ef00d7064c3d04ca66ff30e7fc353903f6075676035f5359db9cee211`. All 22 members are preserved unchanged in raw/. The independent review checked their CRCs and bytes, regenerated the single source from all 20 previously checked modules, verified its exact 1,048-byte original-statement prefix, inspected all genuine diagnostics and reproduced the receipt byte for byte. Nineteen warnings match the previously reviewed style/deprecation/unused diagnostics.

This verifies the standalone full mathematical theorem. Official catalogue checking, statement registration and canonical acceptance remain false in the actual receipt.
