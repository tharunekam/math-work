# The companion section at heights six and seven

For a positive integer $t$ and either sign of an integer $s$ with $s^2=33t^2+46t+17$, take coefficients $1$, $b=12t+7$ and $c=12t^2+19t+8$. The generators on $y^2=(x+1)(bx+1)(cx+1)$ are $P=(0,1)$, $Q=(4t+1,4(2t+1)(3t+1)(4t+3))$ and the companion

$$
 R=((21t+13+3s)/2, (972t^3+2043t^2+1458t+351+(180t^2+249t+87)s)/2).
$$

The requested domain is $mP+nQ+kR+T$, with $k>0$, $|m|+|n|+k$ equal to 6 or 7, and $T$ equal to the identity or one of the three root torsion points. Negating the full point gives the other sign of $k$ with the same abscissa. The lexicographically ordered vectors give 61 at level six and 85 at level seven. All four translates give 244 and 340 charts respectively. The earlier companion certificate covers height five. Points appearing only on individual fibers and unrelated integer coefficient triples lie outside this domain.

## Exact computation

The two sources in vendor reproduce the earlier shell-five integer arithmetic byte for byte. The primary method builds a rational function on the conic, removes its polar part at $v^2=33$, bounds any remaining exceptional integral parameter with an explicit integer polynomial and enumerates both signed Pell branches. The replay independently computes the generic point by adding on the original cubic, certifies its separate dyadic intervals, enumerates Pell parameters by a different unit and evaluates the group word with ordinary rational arithmetic. Shell-five's README gives the proofs of the two bounds and the independent descent.

A chart records the rational numerator and denominator, the subtraction, polynomial, signed bounds, finite poles, integral abscissas and ordinary checks. Five positive marks on the fiber are known:
$$
 t, 4t+1, (21t+13±3s)/2, (16t^2+20t+5)(144t^3+276t^2+157t+24).
$$
Every additional positive integer abscissa triggers direct multiplication and six separate integer-square tests. A successful ordinary certificate is written immediately to candidates before checking the group word. The source association is marked pending, verified or disagrees. Such a certificate remains available after a later timeout or symbolic failure.

Eight numerical checks per chart use the first four positive Pell parameters and both signs. Every requested translate of a vector receives these early checks before expensive symbolic work for that vector. Finite replay can find further marks at larger parameters. A verified regular polynomial identity is classified as a known mark only by exact comparison with the five generic expressions. A constant which can never be a new positive integer is also terminal. An unfamiliar polynomial identity, failure to isolate the signed intervals within the bit budget, an exception or timeout is recorded as unresolved.

## Hosted command

Use Python 3.12 with SymPy 1.14.0; the search uses standard-library integers and rational arithmetic. Run with assertions enabled. The checkout contains all runtime sources. Numerical inputs and candidate results require no network calls. Configure matrix entries from `python -B plan_jobs.py launch.json` (24 entries), set max-parallel to 4 and fail-fast to false, and set each job's timeout to 45 minutes. The default internal limits are 420 seconds per vector and 2,100 seconds per shard.

From this directory, run the following with integer LEVEL, PART, VECTOR_SECONDS and SHARD_SECONDS from the validated matrix. ONLY is its comma-separated selector, empty on the initial run.

```bash
python -m pip install sympy==1.14.0
sha256sum -c SOURCE.sha256
select=()
if [[ -n "${ONLY:-}" ]]; then select+=(--only "$ONLY"); fi
python -B driver.py --level "$LEVEL" --part "$PART" --parts 12 \
  --vector-seconds "${VECTOR_SECONDS:-420}" --shard-seconds "${SHARD_SECONDS:-2100}" \
  "${select[@]}" --out "$GITHUB_WORKSPACE/results/level-${LEVEL}-part-${PART}"
```

Use an always-run upload for each output directory and a separate artifact name for each attempt. Matrix part $p$ owns exactly vector indices congruent to $p$ modulo 12. Every production run starts by binding all four source hashes, the selected chart IDs and the checkout commit in request.json. Each completed chart is written atomically. Partial files record completed ordinary fibers, the available rational function and primary or replay work as it progresses. summary.json lists exact verified, missing and unresolved IDs; retry.txt lists only outstanding requested IDs. The driver exits 3 when any selected chart is unfinished. A hard job kill can leave an unfinished manifest. Retain the partial artifact, including any ordinary six-root data.

To repeat only unfinished charts on the same shard, choose a new output directory and use `--only-file path/to/previous/retry.txt`. To run a single chart, use for example `--level 7 --part 6 --parts 12 --only 42:0`. Optional larger internal budgets can be set in the retry plan within its recorded caps. For a series of full or partial production artifacts:

```bash
python -B merge.py --report combined.json --retry-plan outstanding.json path/to/artifact-dir ...
python -B plan_jobs.py outstanding.json
```

The merger checks each finished manifest, exact source digests, vector identities, nonconflicting duplicate results, and the complementary missing list across all 584 charts. It independently multiplies the three factors for every retained ordinary six-mark result, including an output from a hard-killed job. A missing artifact manifest leaves all its charts outstanding. An empty retry plan means all requested charts have been classified and needs no launch. Inspect any verified ordinary roots regardless of the coverage status.

## Actual pilot

The four shell-five controls exactly reproduced both the stored primary certificates and the two independent signed neighborhoods per chart. The final source verified all four translates of ((-5,0,1)) at level six and the zero-translate of ((-6,0,1)) at level seven. These five production charts yielded no additional integral abscissa. A timed two-chart test returned incomplete and its exact retry list subsequently passed both charts. A known companion polynomial identity was reconstructed and an unfamiliar polynomial control stayed unresolved. On an earlier checkpoint-writer revision, the level-seven chart ((0,0,7)) took 103.814 seconds, recorded separately as a timing observation. Individual cases can exceed the vector budget.

`pilot-artifacts.tar.gz` contains the five final-source pilot directories including their individual manifests. With the original shell-five files at ../companion-shell5 (extract its archived charts first), `python -B pilot_check.py` reproduces pilot-check.json. This local pilot covers 5 of the 584 planned production charts. No six-mark example was found in it. A conclusion about either complete shell requires the remaining chart receipts.
