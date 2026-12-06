# All order factorizations through 700

The companion to inverse-700 supplies 33 additional cyclotomic decompositions. Long decimal factors in the Cunningham tables continue immediately after a terminal backslash onto the next line. Joining those digit strings gives every missing component, including Φ₃₄₉(3) and Φ₆₂₅(3). Direct integer multiplication checks all components and full exponential values independently of the numerical source. The earlier packet checked 666 orders and the extra components cover the remaining 34, including both 349 and 698.

All 700 exact divisor enumerations have been replayed assuming the listed terminal factors are prime. The combined meet-in-the-middle searches retain 927744 product pairs after divisibility by the fourth power of the mandatory root divisor. Only 2, 17, 257 and 1297 pass as fourth powers plus one with the exponent condition; all four are prime. The existing cofactor arithmetic still covers every t from 2 to 701. Primality certification of the 2365 earlier terminal integers and the 147 additional terminal integers is tracked in separate native jobs, with no duplication of the initial checks. The unconditional previously verified interval is recorded separately until the new certificates finish.

    node run.js arithmetic
    node run.js generate 0
    gp -q -f complete.gp > complete.log
    node run.js verify-log 0

Repeat the latter three commands for shard 1. The source table is https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt .
