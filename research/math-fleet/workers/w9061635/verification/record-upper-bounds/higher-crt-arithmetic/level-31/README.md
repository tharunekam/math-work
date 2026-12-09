# Index-30 ordinary arithmetic pilot

The completed generic repeated-period CRT search is being evaluated for the next 31-prime overshoot interval through 117856939876894379285296094. This run uses the first 32 primes, fixes the exact prefix, and strips every power of each observed divisor before bounding the remaining prime count.

The midpoint of the 18-prime class family checked 2,367,538 CRT candidates in 4.888 seconds with zero potential overshoots and zero unresolved cases. The midpoint of the 19-prime family checked 116,266 candidates in 0.241 seconds. Higher-cardinality sample classes have much smaller candidate counts. Full coverage is pending.

The original generic source is retained at add578893a57bd53da4328ba9f47b2a14d336f77. These are ordinary arithmetic measurements. Native Lean feasibility is still governed by the independent exact-kernel pilot run 48243765779.
