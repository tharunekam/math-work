# An explicit cover of 45,571 consecutive sites

The allowed primes are precisely 2 or 3 modulo 5, through 100,000. Starting from the 44,717-site cover, four moves reused rows that had no uniquely covered site. Another 103 two-row changes preserved the interior and extended an endpoint. The final interval of original indices is [-332, 45238], inclusive.

A two-row change uses primes p,q with unique private sites s,t, respectively. If p divides the difference between an exterior endpoint and t, assign p to those two sites and q to s. This preserves all interior coverage provided no site has exactly p and q as its only old covering rows. Indeed, every former site other than s and t retains an unchanged covering row. The contrapositive gives a necessary condition for true maximality whenever both rows are singly private.

Run the following in this directory to regenerate both exact artifacts.

```sh
python3 augment.py ../cover-44717/cover.json /tmp/w388-45571.json
cmp augmented.json /tmp/w388-45571.json
python3 verify_rows.py augmented.json > /tmp/w388-45571-origin.json
cmp augmented-origin.json /tmp/w388-45571-origin.json
```

The independent verifier enumerates primes by trial division, checks all 4,814 supplied rows, constructs a 72,140-bit CRT origin A, and finds the least permitted prime dividing A+j directly for every j from 0 to 45,570. The packed little-endian 32-bit witness hash is `0e5df49c10ceb7bb0ddd62fcae2fec50e446f5cfb3f8b05971f35646c807e1f1`. The row file and origin JSON have SHA-256 `866584e4b11d61b615393b42654e5e40424525b9b004daf62c1967c3bf89a966` and `589dccae5a71bba2af1d949338eb5b3c743a58de9f1b380cc6f24c29022f463d`. This is an arithmetic certificate with a complete independent replay. The earlier 41,999-site example has a separate Lean verification stream. Its recorded native prefix covers 19,456 positions. The 45,571-site result here is the independently replayed arithmetic certificate.
