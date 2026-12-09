# Cached cubic Gram products

The observer projector uses the same cubic Gram minors and modular rank certificate as the preceding implementation. Each Gram entry is a linear form in the seven distance increments. Products of three such forms are cached together with their projection modulo the selected good prime. A determinant is the signed sum of six cached products.

The enumeration follows the established order of triples and mixed minors. Minors involving only old pins are already equations of the anchor. Once projected rank is full, the rational fiber is empty. Otherwise the selected integral minors are assembled from the same cached integral products and projected exactly with the existing common-denominator matrix. All retained equations are original necessary Gram equations.

The audit in `modular-observer-rank-cached-audit.json` compares 280 full and partial observer profiles across seven anchor types. Every returned exact row and empty-fiber result agrees byte-for-byte. A second audit checks the first 1,000 hereditary profiles of template 1856, in its greedy pin order and 55-dimensional anchor source. Every selected exact row again agrees. The measured projection times were 50.734 seconds for the earlier calculation and 18.767 seconds with the cache.

The full original-index outputs for templates 4, 29, 308 agree byte-for-byte with the corrected reference bundle. The replay is `modular-observer-rank-cached-full-replay.json`, pinned to c017815aeee5c77aab568ebeacd32249b5d4b383.

A separate five-spoke calibration experiment produced 9 and 20 finite spectra for reference templates 4 and 29 under index generation 2. Complete-profile calibration produced 0 and 2 respectively. The earlier calibration completed with zero open grades and zero nine-site words in both checks. Its second case took 76.170 seconds. The production enumeration continues to calibrate complete spoke profiles.

The root-spoke checkpoint driver writes completed disjoint ranges and validates all seven before joining profiles. Each range carries its source commit, and each final receipt records its pinned hereditary index. Native Lean integration and the root Lean theorem remain pending.
