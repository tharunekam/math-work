# Nonzero-shift bounds for cardinality 52

ShiftedFibers.md derives the equality of the two nonzero-shift autocorrelations and the integer linear inequalities obtained by bounding its two sides. Four production rows separate a stored rounded relaxation point. The largest of the four evaluates at 29,560,781,942,542 / 10,000,000,000 above its bound. With 103 additional rows the floating upper gap on branch 0 fell from 566.0500458779 to 564.4322329786. Both bounds leave the size-52 case open.

Run `python3 verify.py` here and compare the result to `validation.json`. This replay uses the Python standard library. It verifies all four production rows, 8,016 quadruple identities, 16,032 full inequalities and 45,090 localized inequalities on 501 small sets.

The original self-contained archive `size52-shifts-research.zip` has SHA-256 `38f1d950944d4a2cad85d0c76a40b41189ff0c4aeafec2f4377682af64c42e2c`. It includes the optimizer, its inputs, the numerical optimization transcript, the human proof and the independent checker. Its internal SHA256.json covers the 23 payload files.
