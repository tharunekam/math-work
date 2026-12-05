# Individual counterexample search in smooth-period residue classes

The known primes in each candidate pool are at most one million and their Fibonacci pair periods divide the specified D. The sieve computes the least pair period by recurrence and modular fast doubling, with candidate period multiples verified explicitly. Only 19-smooth conductors divisible by six between 5,040 and 100,800 were ranked. For the two selected conductors D=55,440 and 100,800, the pools contain 82 and 87 primes respectively. A larger prime may have period dividing D as well.

For each parity and conductor, fit one residue per prime to 4,096 admissible pairs by 16 deterministic coordinate-search restarts. The best full-pool fits leave 189 and 210 sampled pairs uncovered for 55,440 (even and odd input), and 177 and 195 for 100,800. Thus those particular assignments do not cover the sampled pairs. Retaining the twelve smallest primes in each fitted system produces four congruence classes that can be swept in 64-bit range.

The sweep tests every integer in those four classes in the interval from 10,000,000,000,000,001 to 9,000,000,000,000,000,000, inclusive. It counts each input once within a parity. There are 48,146 distinct even inputs and 48,686 distinct odd inputs. The two even classes share 541 inputs. Every even input has at least 22 distinct admissible odd prime residuals, and every odd input at least 23. The minima are attained at 912038085912491222 and 1904640948523459511 respectively. These results apply only to the four stated classes and interval.

The verifier precomputes every distinct admissible Fibonacci shift at this height. A shift whose residual shares a wheel factor can give a prime only when the residual equals that particular wheel prime; the equality cases are counted separately. Other residuals are tested with deterministic 64-bit Miller–Rabin and 128-bit products. Early exits occur only after reaching the already attained minimum; every new minimum and its associated input are counted to exhaustion. The Python replay reconstructs the union sizes and uses SymPy to independently enumerate every prime residual at all 15 successive minimum records, with full witnesses for both final minima.

Run the selection and checks from this directory:

```sh
node select.js > /tmp/classes.json
cmp /tmp/classes.json classes.json
c++ -std=c++20 -O3 sweep.cpp -o /tmp/period-pool-sweep
/tmp/period-pool-sweep classes.txt 0 10000000000000001 9000000000000000000 > /tmp/pool-even.log
/tmp/period-pool-sweep classes.txt 1 10000000000000001 9000000000000000000 > /tmp/pool-odd.log
cmp /tmp/pool-even.log direct-0.log
cmp /tmp/pool-odd.log direct-1.log
python3 check_sweep.py > /tmp/direct-review.json
cmp /tmp/direct-review.json direct-review.json
```
