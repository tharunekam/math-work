# Independent exact matching-flow replay

Input frontier: b9e5a9bed7c3d2d50e64474c856b358ecbc46ffe, SHA256 28781c4eb02ebe200d038b3b6b42890fc51df69db5b10d071f5d1c37f85e98f4.

Published certificate commit f04d28ac664b55c1378b7156310ef5b272133f8f, blob 5b25fa050f7080f8879f22158b77984a5b038785. Published verifier commit c3013b5cedfd45bc040a2b1cadc12edd6ada8bf1, blob fa1bd315b71c355c24b96867e090618e982842bf. Both read back against executed bytes. Math argument: 5d777e3c0064f9d1f21257573597ba51f51db6ea.

Replay: from this directory, run python verify.py using Python 3.13.5. Standard-library integer verification, independent of the LP discovery (NumPy 2.3.5/SciPy 1.17.0). Local run exited zero, empty stderr. Exact verifier SHA256 4d2c0eefa29b6fa28f26b458653dae969c1d07ddf50e4c2ec1e601046382f049; certificate text SHA256 7229f641eade74508a99d695dda8a155f7f3e3f11cc894cdd417873f5f2253bf.

```
stage 1 exact [0, 1, 15, 14, 1, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 211 41 72 0 rhs -23502358
stage 1 exact [0, 2, 14, 14, 0, 1, 0, 0, 0, 0, 0, 0] rank 6 columns 303 50 100 0 rhs -156934075
stage 1 exact [0, 3, 11, 16, 1, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 382 54 109 0 rhs -2049107183
stage 1 exact [0, 3, 12, 14, 2, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 566 64 142 0 rhs -1202873837
stage 1 exact [0, 3, 14, 10, 4, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 844 69 153 0 rhs -493625
stage 1 exact [0, 3, 14, 11, 2, 1, 0, 0, 0, 0, 0, 0] rank 6 columns 1054 98 259 0 rhs -79482066
stage 1 exact [1, 0, 15, 13, 2, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 305 50 100 0 rhs -1006525078
stage 1 exact [1, 1, 13, 14, 2, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 594 79 196 0 rhs -262525797
stage 1 exact [1, 1, 14, 12, 3, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 761 84 208 0 rhs -269233927
stage 1 exact [1, 1, 15, 10, 4, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 876 85 210 0 rhs -1040927711
stage 1 exact [0, 2, 15, 13, 0, 0, 1, 0, 0, 0, 0, 0] rank 7 columns 304 50 100 0 rhs -13866071
stage 2 exact [0, 2, 16, 10, 2, 1, 0, 0, 0, 0, 0, 0] rank 6 columns 787 93 247 0 rhs -839652
stage 3 exact [0, 2, 13, 15, 1, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 307 50 100 117 rhs -1086583603
stage 3 exact [0, 3, 13, 12, 3, 0, 0, 0, 0, 0, 0, 0] rank 6 columns 729 68 151 138 rhs -902500728
exact coverage: 62 prior rank pairs, 14 excluded rank pairs, 11360 columns; 48 unresolved pairs in 40 histograms
```

Generated frontier.json SHA256 d753022b0b2238285d0c288a372721e519c3b52a093209f3f78eb31b1a3f93f6. Two entire histograms excluded. Conditional result only; no Lean root proof or upstream filing. No constructive interval changes.
