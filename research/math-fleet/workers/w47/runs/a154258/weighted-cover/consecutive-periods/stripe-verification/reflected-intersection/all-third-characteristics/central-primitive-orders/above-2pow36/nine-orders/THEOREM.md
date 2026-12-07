# Removing normalized order 800

At true period 4800 the roots alpha,beta of x²−x−1 have order 4800 for each prime characteristic greater than 5. Consequently alpha^1200 has order 4 and L1200=0 modulo that prime, whereas the same calculation excludes prime divisibility of L400 and L240: either divisibility would force the period to divide 1600 or 960. Thus the prime divides the explicit integer L1200·L80/(L400·L240). Multiplication of exact integers in order-4800.mjs verifies its complete factorization as
```
4801
434353132447792437313298765453570531365913726307826738327056001
27096618456036920128682868938465398341403509562400553901610581411201
```
4801 passes integer trial division to its square root. The two larger primes each have an accompanying elliptic primality certificate. In PARI/GP, read the corresponding certificate expression into c and verify primecertisvalid(c)=1 and c[1][1] equal to the stated prime. The initial Lucas-table factor hint came from the Mersennus Lucas tables. The exact product and primality certificates supply the proof.

On the twenty-five-point cuts of both index orbits the first prime has peak counts 8 even and 5 odd; each large prime has peak 2 on both parities. All are measured in 625 cells. For any true order 4800 prime this entire odd grid has order 25, so the regular measure costs at most (8/625)/S5, strictly below 1/8. No prime of this order can serve as the expensive characteristic from the ten-order theorem. Nine normalized orders remain. By the upper-cutoff certificate in the previous commit every such expensive prime exceeds 2^36.

Running nine-tail.py on the unchanged inputs in the parent directory now gives exact overall lower bound 11266116379468772444678315418352076735515000/11266116456226278905316831039905152037289984, or 99.99999931868708477429 percent. Its 966 raw rows have uncompressed SHA-256 a8431c3dc7d7dfac0b1bd1bc443631355bea7e997ae12428221a4cdd9d4ebcae. The preceding fixed input and depth definitions apply.
