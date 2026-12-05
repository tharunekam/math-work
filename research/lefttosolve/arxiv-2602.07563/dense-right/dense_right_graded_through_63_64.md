# A canonical ordered-pressure overlap with the first-pole physical arc

The balanced ordered pressure saddle extends on both closed natural-circle arcs through \(t=63/64\), where \(u=(2t\pm i(1-t^2))/(1+t^2)\). Its new endpoint obeys \(|(1-u)/(u-1/2)|<.03149\), inside the independently established first-pole Mellin physical arc through modulus .03870. The result identifies the continuation of the ordered pressure BVP to an overlapping domain. The Mellin and ordered physical asymptotic formulas on the full intervening arc require a separate comparison.

Use the already joined weighted pressure arc through \(61/64\) (manifest 8ed63044d1b2036583aa8ce2752091d917362de7). On the remaining interval use the same weight 100 and preconditioned Taylor model with the strictly increasing spatial mesh
\[
 x_i=\frac1{32}\frac{i}{N}+\frac{15}{32}\left(\frac{i}{N}\right)^2,\qquad 0\le i\le N.
\]
All nodes, cell lengths, and midpoints in the stated runs are exact binary64 dyadics. The Hermite secant estimate uses division by the true positive cell length. Binary64 rounding of this additional one division, together with subtraction of exact floating endpoint data, has relative error bounded by the same \(4\cdot10^{-16}\) guard; the absolute underflow allowance remains more than sufficient here. On every cell both the IVP trial integration and all continuous residual and derivative checks use \(h_i=x_{i+1}-x_i\) and the actual starting node \(x_i\). The global contraction integrates row errors with these same positive lengths. Boundary normalization and the initial-value seam proof are unchanged. The older uniform-grid integral formula for obtaining a first-ever physical anchor is disabled in the graded checker. Instead we compare the first graded ball with the already proved last uniform weighted ball at their shared endpoint.

The three exact dyadic blocks are \([61/64,31/32]\) with \((N,D)=(2048,8192)\), \([31/32,125/128]\) with \((4096,16384)\), and \([125/128,63/64]\) with \((4096,32768)\). Here \(D\) is the denominator of the natural-circle parameter grid. These 512 closed spectral cells were checked in 32 batches with all internal seams. A separate exact rational comparison and endpoint re-computation checks all 31 inter-batch seams, including the changes of spatial and spectral mesh. The new shooting residual has Lipschitz constant below .257 throughout; the lower moduli of the two state denominators exceed .002436 and .47770. The minimum internal and external seam margins exceed \(1.6167\cdot10^{-7}\) and \(1.6807\cdot10^{-7}\) respectively. The inclusion into the previously anchored branch at \(61/64\) has margin \(8.29604508719\cdot10^{-6}\). Conjugation gives the lower arc.

~~~sh
g++ -pipe -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_graded_shoot.cpp -o dense_right_graded_shoot
g++ -pipe -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_graded_anchor.cpp -o dense_right_graded_anchor
python dense_right_graded_shoot_cover.py > dense_right_graded_shoot_cover.out
python dense_right_graded_seams.py > dense_right_graded_seams.out
~~~
Both drivers exited zero. The graded profile arrays are indexed by spatial mesh nodes and require integration with the actual cell widths in any subsequent physical fluctuation check.
