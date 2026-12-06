# Eight-defect old-row integer dual screening at extra budget 16

After the hereditary extension and capped native search in a4dd5227583256c928cf3dc33b071d2b9547cbe0, there are 19484 eight-defect classes representing 103536771 labelled masks. For each, compute the residual old five-point rows and their incidence with each of the 234 noncollinear extras. Nonnegative integer row weights w with column sums <= B and row sum > 16 B contradict the extra budget. The optimization is solely a certificate proposer; the accepted certificates are all checked with independent unbounded integer sums on the point masks. All unsuccessful proposals remain in the roster. This removes 9937 classes and leaves 9547 classes representing 50026353 labelled masks.

Actual stdout:
```
{"tested":19484,"excluded":9937,"excluded_labelled":53510418,"remaining":9547,"remaining_labelled":50026353,"solver_failures":0}
```
Command: OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONWARNINGS=ignore timeout 170 python eight-old-dual16.py eight16.stdout eight-old-dual16.cert.jsonl >eight-old-dual16.stdout 2>eight-old-dual16.stderr
Observed exit 0, empty stderr, SciPy 1.17.0.
Source blob f8d2beb73e3134aea9739a04b6a6aa5be6398d4e SHA256 f7768387c93c00aecfaa558748d050ccff3d4354f4029b0a36ab2b1be23ef475.
Stdout blob 69d1d2e804f10d8acb434e6b905addbfc3db463e SHA256 fb71e195ad384aaab506644c09fafb48dfa2cf0a8080322a79e796d992735252.
Certificate JSONL 9937 lines, 2352949 bytes, blob b5a3c79b264aba9166420cb2e748d532f7737469 SHA256 3fd4d950286969dea6883674e429bd875c1c5d8a06329cb4afe4fb7cdf996cff. Full stream retained in execution archive, not yet uploaded in full to GitHub.
No kernel registration or complete eleven-defect exclusion. The hereditary argument requires retaining every unknown, including feasible relaxations.
