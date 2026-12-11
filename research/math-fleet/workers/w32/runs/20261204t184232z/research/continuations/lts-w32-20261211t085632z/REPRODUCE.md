# Reproduce the complete exact experiment

Run python3 construct.py followed by python3 replay.py (Python 3.10+; no third-party libraries). The first creates results.json with all stored coordinates/lifts and certificates, the second creates replay-results.json. The original complete execution recorded the following SHA-256 digests:

f92016dc0bd3484ae0a1e55abbb6b5504248eb926f6b71fc8907fd578d023095  construct.py
2e0ebb8630f9708a71f5e3f83fc2d081035ad04963b119fc82544cc4d91116dd  replay.py
1849e099c057b2942859c042a68785720f1555c49c9d341dddec72e96961abb2  results.json
70a97bdac5cb0a7fcc559d2e9adc68434f165777f91234e348f666043e40256c  replay-results.json

All 1,625,088 mixed pairs replayed. Both executions succeeded. Complete integer artifacts can be regenerated from the exact sources. No external reviewer or new Lean compilation. All finite gcds 1; six cases, four moderate and two separated controls.

n, k, mode, K, local palette per q, min pinned palette each direction, common label degree each direction, certified buffer words:
96,3,moderate,4814,4,95,2,1
320,5,moderate,53482,41,318,3,1
1120,7,moderate,654852,351,1117,4,1
384,3,moderate,67634,4,383,2,1
96,3,separated,4814,4,95,2,4
320,5,separated,53482,41,318,3,4

All eight buffer words occupied. Moderate cases have seven words failing the diameter test even in the smallest group; separated controls four. No new root-scale gain; all actual pinned palettes n-d. The matched controls differ in physical radii. This is scoped research only; preserve foreground generation 131 and integrate only after review.
