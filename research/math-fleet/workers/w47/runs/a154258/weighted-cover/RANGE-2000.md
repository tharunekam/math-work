# Complete exclusion through 2000

Both parities exclude coverings by any subset of the 302 odd primes up to 2000. The periods are calculated exactly from the first return of the Fibonacci state. The lifting certificate removes 80 groups, leaving 51 primes. For every group, sum its worst attainable proportions of forbidden index pairs on the preserved cosets. This sum is strictly below one. Thus witnesses avoiding the remaining primes can be lifted to avoid the group, with Fibonacci parity preserved by an index stride divisible by 6.

To reproduce, build the C peak counter with `cc -O2 -shared -fPIC fib-peak.c -o /tmp/fib-peak.so`. Run `python3 refined-peel.py 2000 b2000 /tmp/fib-peak.so`. Its companion peel.py supplies prime enumeration and factorization. The independent check `python3 replay-peel.py b2000/refined.json` verifies the recorded costs by integer frequency counts. For P=0 and 1 run `./weighted-core 32768 P 47 b2000/refined-core.txt 100000000 32`. The two searches reported cover=0. Every sampled pair has eligible indices and parity. Pointwise primality is outside this finite obstruction test.

Any complete counterexample progression would therefore require an odd prime divisor of its step at least 2003. Combined with the earlier 25-prime bound, the step is at least 2003 times the product of the first 24 odd primes.
