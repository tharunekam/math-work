# Native replay of the integral join and mapping-cylinder certificates

A fresh clone of the W112 branch ran both committed verifiers consecutively with Node.js v24.22.3. Both programs completed with combined status 0. The verified blobs are present at commit `c12d562f94e8f86c80f3423ab3048e058038e221`.

```sh
node --version
node research/lefttosolve/mo-364725/acyclic-join/three-prime-family.js
node research/lefttosolve/mo-364725/crt-mapping-cylinder/verify.js
```

The join verifier blob is `b5d41142464e9388de44970c7f21ddc4e2d8cf69`. The mapping-cylinder verifier blob is `31c0aaceb4f360a7ba53927a2f8c37241e1a1499`. The following JSON records the complete emitted values, with whitespace normalized.

```json
{"node":"v24.22.3","joins":{"counts":[1,9,36,84,56],"smith":[null,{"rank":1,"nonunit":[]},{"rank":8,"nonunit":[]},{"rank":28,"nonunit":[]},{"rank":56,"nonunit":["43"]}],"join3":{"checked":1960,"columnPivots":1830,"rowPivots":118,"largest":2,"reducedSize":12,"absoluteDeterminant":1},"join5":{"checked":1960,"columnPivots":1849,"rowPivots":91,"largest":2,"reducedSize":20,"absoluteDeterminant":1}},"mappingCylinder":{"faceCounts":[573,4370,7998,4200],"oldApex":16,"chartSheets":[3944,72,120,18,30],"parts":[1974,1970,72,120,18,30],"split":{"j":0,"left":2383,"right":3745,"i":7687,"k":7957,"units":[7526,7688,7582,7768],"reduced":[[2,3],[-1,-2]],"parts":1970},"exact":{"checked":4200,"columnPivots":3212,"rowPivots":985,"largest":3,"reducedSize":3,"absoluteDeterminant":1}}}
```
