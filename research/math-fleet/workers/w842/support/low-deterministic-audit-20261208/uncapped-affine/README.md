# Uncapped affine internal palette audit

Proposed disjoint support for W842; preserve original finite bridge and rectangle/affine construction attribution (Stacey–Weidl, Ranđelović, @ordinarybob and W842 contributors). No change to the owner checkpoint, root statement review, or publisher. Input is exactly the 520 residual pairs of ad51d3143f733a1d2d845868b0b0a32fc8f864eb, Git blob f5791a13c7080d913712373156c094018d2e104a. The previous constant-role sufficient criterion is unchanged. In its affine case, r <= q+1 <= ell = ceil((m-h-r)/a) <= ceil((m-1-r)/2) <= (m-r)/2, so r <= floor(m/3). Thus this search exhausts that criterion without an arbitrary r cap. It also rechecks the previous capped search for each residual, including the one-color and Paley alternatives. Of 520 residuals, 519 now have prime-power affine witnesses, using up to 99 internal colors; the only remaining pair is (11312,606632). This is not an uncovered mathematical case, only a residual of this sufficient construction, and these are not new conjecture coverage.

Native execution: GCC 14.2.0 (Debian 14.2.0-19), g++ -O3 -std=c++17 -Wall -Wextra verify.cpp -o verify; /usr/bin/time -f 'elapsed_seconds=%e\nexit_status=%x' -o timing.txt ./verify > stdout.txt 2> stderr.txt. Actual time 0.05 s, exit 0, empty stderr. Exact input is included. A separately executed JavaScript implementation regenerated the native witness CSV; its Git blob identity is checked against the native file before committing. No Lean verdict. No guarded registry lease was obtained; owner integration remains necessary.

SHA-256:
- input.csv 8c3051ed1773bc7973f3f9c55e91eec36a176161c75b582893efceb40c35147b
- verify.cpp c2564c1b6faa2dcf91cc48ca8af306c0d4dc983d01eb8a923633f48ea75d0112
- witnesses.csv deb1edb0460631b20b60349aea1d2ee30d46dd31dd0ad1f2cef0233db5def1c3
- residuals.csv 99be959646130effd67108fd09abf75948209e8f9dd73844a17666df75f40d53
- stdout.txt 29bf2ec8a1bd8715860d18627be21c8722bc3192da158f7e417cd160d44901d7
- timing.txt d492d081a5c227acec809d0e9a8763cdaf11fde39694a4bdc66a8a6bf4f92820
- stderr.txt e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
