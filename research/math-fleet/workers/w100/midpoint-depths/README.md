# Minimum subdivision depths for Jones’s 27 sign polynomials

JD Jones’s nine spectral certificates contain three rational sign polynomials each. Jones’s verifier bounds a polynomial on a dyadic interval by evaluating a recursive lower estimate. When that bound is negative it tests the two half-intervals. The original 27 positive outcomes have been checked by the catalog kernel in the companion interval packet.

The Lean lemmas in `DepthPath.lean` prove two statements about the exact published verifier. A passing depth remains valid at every greater depth. A path whose lower test fails at every node forces the verifier to fail at that path’s length. Both proofs and their imported objects were checked on Lean 4.33.1 with `propext`, `Classical.choice` and `Quot.sound`.

For each witness, `failing_paths.py` uses exact integer coefficients to find a failing path one subdivision shorter than Jones’s successful depth. The left child represents the substitution `x/2` and the right child represents `(1+x)/2`. Multiplication by the same positive power of two at each node avoids fractions during path selection. The generated Lean proofs check the paths again using Jones’s original rational affine operation and lower estimate. The 27 paths and their depths are in `paths.json`.

Run the companion midpoint-intervals packet’s `build.py` and `combine.py` first. Copy `DepthPath.lean` to the resulting module directory, then generate the field-specific proof sources with `python failing_paths.py "$JONES_CHECKOUT" "$MODULES"`. The program checks the original Jones spectral source digest before producing its arithmetic inputs. [JD Jones’s source](https://github.com/JD-Jones-ASES/EuclideanMidpointRigidity/tree/4929a3c843e8b8c2905581575d9d5644694e0c79)
