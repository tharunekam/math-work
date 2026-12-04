# Bounds for a periodic obstruction

For both parities, a relaxed 19-prime cover of the admissible Fibonacci shifts through 10⁹ is impossible. At this stage every obstruction needs at least 20 distinct odd primes. The even and odd cases contain 398 and 417 shifts. Compile with c++ -std=c++20 -O3 cover512.cpp -o cover512 and run ./cover512 1000000000 P 19 512 3 for P=0 and P=1. The algorithm admits a free slot for any three shifts even if no prime can cover them. A negative answer excludes all genuine covers with the stated budget. See ../finite-cover/EIGHTEEN.md for the covering argument.
