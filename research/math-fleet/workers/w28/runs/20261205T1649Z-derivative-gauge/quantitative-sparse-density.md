# Quantitative decay at typical and sparse binary inputs

The block selection in [the full exceptional-set proof](full-exceptional-set-and-sparse-digits.md) also bounds the rate at individual inputs. For every ε>0 and every fair-bit Martin-Löf random x,

    μ([x−h,x+h]) = O_(x,ε)(h (log log(1/h))^(1+ε) / log(1/h))   (h↓0).

The same holds at Lebesgue-almost every x. For x obtained by inserting zeros at the binary positions 2^(2^j) into a Martin-Löf random fair filling, the corresponding numerator is (log log(1/h))^(2+ε). Both statements hold at all sufficiently small radii. Since each one-sided increment is bounded by the symmetric mass, the rates also apply to each one-sided difference from F(x). They give F′(x)=0.

Here is the modification. The summable squarefree approximation intervals from the linked paper put every such individual point in some D_n. For a block K=2^j≤k≤2K use a rational threshold c_j comparable to (j+1)^(1+ε)/K in the fair case, and to (j+1)^(2+ε)/K in the sparse case. It is enough to use rational ε>0 and rational approximations within a factor of 2 (the finitely many larger thresholds at small j are immaterial). The observable block uses the same finite law through Y=2^(6K), with the same finite separation test. For h≥2^(−2K) the overshoot exception O(2^(−6K)/h) is o(c_j h), uniformly at large j.

The selected intervals have total underlying radius O_n(1/(Kc_j)). Their fixed open dilates have fair mass O_n(1/(Kc_j)) or sparse mass O_n(log(2K)/(Kc_j)). In both cases the block probability is O_(n,ε)((j+1)^(−1−ε)), with finite sum. Pulling the uniformly effectively open covers back to the independent input bits gives a Solovay test for each n and rational ε. Every random input eventually avoids these blocks. Hence the full mass quotient at dyadic h=2^(−k) is O(c_j) for K≤k≤2K. Since k is comparable to K and log k to j+1, these are precisely the rates displayed above. Monotonicity interpolates from dyadic h to every radius at a cost of at most a fixed constant.

This is an arithmetic refinement for this particular singular distribution. No optimal rate or scholarly priority is asserted.
