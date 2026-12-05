# Finite capped Sidon prefixes

The tuple in D1-H9.json gives a feasible prefix for coefficient 1 through horizon 9. It begins at zero. Its element of index 512 is 2,238,756, below the cap 2,621,440. Increasing the coefficient preserves feasibility, and restricting the tuple preserves feasibility at every smaller horizon. A finite obstruction for any positive coefficient must therefore occur above horizon 9.

The independent checker enumerates every positive difference and checks every dyadic bound. It runs under Python 3 with no dependencies.

```console
$ python3 check_witness.py D1-H9.json
D=1, H=9, 513 marks, 131328 distinct positive differences
```

The generating search started at zero and repeatedly appended the smallest natural number whose positive differences to the preceding marks were all unused. At horizon 10 this greedy path ran out of candidates within the cap. Other prefixes at that horizon remain possible. The finite tuple is evidence of feasibility only.
