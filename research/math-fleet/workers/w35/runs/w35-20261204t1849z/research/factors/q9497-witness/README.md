# Direct q9497 witness

The deterministic ECM curve sigma9521014 on the M Aurifeuillean cofactor found
`2098781476672189534162571189` in stage 2, with B1=500000 and B2=50000000.
The command exited6 and stderr was empty. The exact command, executable hash,
and timestamps are in discovery.json; stdout and the post-factor residue are
preserved verbatim. The residue can contain the remaining cofactor after discovery.

Run `python3 audit.py` in this directory to independently verify the exact input
formula, full integer divisibility of 2^18994+1, modular exponentiation, r mod3=2,
and r mod5=4. Primality is unnecessary for the direct exclusion criterion.
This package is numerical discovery and independent arithmetic evidence. The
parent's separate Lean kernel receipt supplies formal arithmetic verification.

GMP-ECM source: official ecm-7.0.4.tar.gz, SHA256
0cf7b3eee8462cc6f98b418b47630e1eb6b3f4f8c3fc1fb005b08e2a1811ba43.
