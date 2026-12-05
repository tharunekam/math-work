# Synchronized Cunningham chains for Erdős 647

The default shard tested 536870912 endpoints of the form n=20952672380640·(17v+12), with 100000111≤v≤636871022. Every endpoint failed. At v=135747726, n=48352719949445137786560 passes shifts 1 through 10. Its successive divisor counts through shift 11 are 2,4,4,6,4,8,8,8,6,12,16. The last predecessor factors as 11·67·103·636965919951589859, which gives 16 divisors against a budget of 13.

The coefficient is 4·360360·19·23·29·31·37. These endpoints are 13 mod 17. Earlier affine endpoints were 0 mod 17, the square-parameter endpoints were 16 mod 17, and the generated dyadic-chain endpoints were in 3·⟨2⟩ mod 17. Each earlier class is disjoint from the new class.

**Why both chains are necessary.** Let d range over 1,2,3,4,6,8,12. Every such d divides n. At d>1 every prime divisor of d also divides n/d, so gcd(d,n/d−1)=1. A composite n/d−1 has at least three divisors and therefore τ(n−d)≥3τ(d)>d+2. At d=1, n−1 is 2 mod 3 and cannot be a square; if composite, it has at least four divisors. Each of the seven numbers n/d−1 must therefore be prime. The divisors 8,4,2,1 give one first-kind Cunningham chain and 12,6,3 give a second one.

**Default shard.** Exactly 1898112 parameters survived sieving to prime 4000. Exactly 269 endpoints had all seven prime cofactors confirmed. Their first-failure histogram was k=5 at 244 endpoints, 7 at 12, 9 at 10, 10 at two, and 11 at one. Among the 269 joint tuples, 38 also had the prime cofactor at d=16; five had prime cofactors at both d=16 and d=32. The prefix comparison is among these joint tuples. Other endpoints can be eliminated by a forced condition as late as shift 12.

**Independent replay.** The primary sieve uses byte-array residue classes and base-two strong compositeness witnesses. The replay builds translated periodic integer masks from a different normalization and applies an independently implemented base-three strong test. It checks the exact factorizations through each first failure and verifies 6649 distinct primes via recursive Lucas–Pocklington certificates. SymPy independently factored all eleven predecessors of the best example during the scratch verification.

Run these commands from this directory on Linux with Python 3 and GNU coreutils `factor`. Each accepts optional `--start-index`, `--count` and `--output-dir` arguments. The range is start through start+count−1 inclusive. Use one output directory per shard.

```sh
python3 search.py
python3 replay.py
python3 check_summary.py .
```

Run `python3 make_ten_pass.py --output /tmp/TenPass.lean` to render the exact proof source from the default evidence. Its SHA-256 is `85d813b7bb0f13f7bef30e28b13428eac6dd8a34a744432f916fd317cb79df31`.

The next contiguous index is 636871023. For a fresh shard of length 536870912 the commands are

```sh
python3 search.py --start-index 636871023 --count 536870912 --output-dir results
python3 replay.py --start-index 636871023 --count 536870912 --output-dir results
```

The only code needed for these commands is `search.py`, `replay.py`, and `certificates.py`. On the development host the default shard took 44.23 seconds and 28672 KiB peak resident memory to search, followed by 44.95 seconds and 73012 KiB to replay. The combined observation was 6.02 million indices per second. `evidence.json.gz` preserves all exact arithmetic and primality certificates. `result.json` and `replay.json` are concise machine-readable receipts, while machine-dependent timings are stored in separate performance files.

For a production artifact, run audit_shard.py with its API digest, source commit, exact joint-chain directory from that revision, shard number and output receipt. The collector checks the four input hashes, all three output hashes, artifact digest, covered interval and matching summaries. It compares every reported failure against the hardened shape checks. Full arithmetic can be independently rerun with replay.py using the artifact’s start index and count.
