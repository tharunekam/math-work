# W35 third bounded factor batch

This packet extends exact factor discovery for the two remaining H1 cases,
7321 and9497. It keeps the reviewed v2 factor verification, residue handling,
input validation, source pin and build positive control unchanged. Only the
disjoint sigma shards and bounded execution dimensions change.

Each cofactor has eight lanes of eight curves. Lane i uses sigma
4000000+100*i through4000007+100*i. None overlaps the hosted1m/2m blocks,
the local q7321 blocks around1000–4400, the local q9497 blocks around9.5m,
or the q7321-L representation benchmark at sigma3000000.

B1=1000000 and B2=100000000; each curve is limited to300seconds and128MB
stage2 memory. Each job has a1800second total runner-script budget including
build. Four jobs per q run concurrently. Separate workflows let a completed
q search be cancelled without cancelling work on the other remaining q.
Every job stops after an independently verified proper factor and uploads
full inputs, raw logs, command receipts, saved residues, digests, and explicit
attempted/completed/remaining sigma lists. Timeout and budget exhaustion
remain incomplete computation, never negative mathematical results.

No Lean theorem or target completion is claimed by this packet. A useful
factor must next be checked in Lean against the exact target hypothesis.
