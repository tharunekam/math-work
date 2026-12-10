# A sufficient condition for a norm in a screened set

[Argument and examples](../../../../research/pointwise-representability/product-norm/README.md) · [Lean source](../../../../lemmas/SunProductNormA62e.lean) · [Exact named reports](receipt.json) · [Archive checks](archive-check.json) · [Verified ZIP](accepted.zip)

[Run 48467629253](https://github.com/tharunekam/math-work/actions/runs/48467629253) verified commit dc8d7b94cce647f0f73334f32fd71ef355edc847. The [manifest](request.json) pins the two inherited modules and the new source 4fa84e84cb68b970631234b141f66b9043819218. The verification harness was adapted from the original sharp-residual harness by a639.

The run compiled the three original sources, two independent contracts expanding the predicates, and an audit file. Every command exited successfully. A fresh Lean kernel replay of the contract module included the complete imported environment. Its 11 named reports comprise five inherited declarations, four new results and two contracts. The four new results are charge_prime, charge, charge_product and product_norm. All reported axioms belong to the permitted set. The [first run](failed-48467339854/) failed on a local instance style warning. The final revision makes one binder change and leaves the statements intact.

The downloaded ZIP matched the recorded workflow digest. All 67 archive entries, 48 output streams, source and object hashes, the compiled contracts, the named reports and the replay marker were checked. The examples and the stronger discussion of the number of exclusive primes are independent of this Lean verification.

Run the numerical check with `python3 -I example.py`. The [output](example.json) confirms the finite example and modular divisibility for the symbolic one. A uniform successful choice of multiplier for Sun's problem remains open.
