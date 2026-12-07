# Moving horizontal stripe at vertical period 720

For one explicit arithmetic progression of multipliers coprime to 6, and for **every** pair of exponents with `l = 720v`, the integer `1 + m 2^k 3^l` has a proper divisor whenever `k mod 720` lies outside `{82, 226, 514, 658}`. This covers 716 of the 720 infinite horizontal classes, for all vertical translates. Full coverage of the four residual classes is still open in this checkpoint.

The 15 stationary factors leave 20 horizontal residues. A 26-factor moving packet covers every `k=3+60u` on this stripe, by checking all 19,600 pairs modulo 140. A disjoint four-factor packet covers every `k=103+180u`, by a complete modulo-three plane check. The 45 CRT conditions are mutually coprime. The included script verifies the periods, evaluates every required cell, reconstructs an admissible positive representative, and proves properness for all larger members of the progression.

Run `python3 stripe_720_partial.py`. The methods and data here are an independently reproducible finite arithmetic calculation. The separate period-2160 and period-2520 complete stripe theorems also have Lean kernel proofs.
