# The first positive 355-wheel target is represented

At the exact integer N in receipt.json the registered representation is (prime p, Fibonacci index 4567, Catalan index 1). All three values are included in the receipt; both N and p have 5,432 bits. See ../ecpp.py for the exact pinned-input and process checks. To check the archived certificate independently with PARI/GP:

```sh
gzip -dc certificate.gp.gz > certificate.gp
python3 -c 'import json; print("n="+json.load(open("receipt.json"))["prime_decimal"]+";c=read(\"certificate.gp\");if(c[1][1]!=n || !primecertisvalid(c),quit(1));print(\"PASS\");quit(0);")' | gp -q -f -s 128M
```

This proves a single residual prime and a representation of a single input. It is not a Lean or upstream root acceptance.
