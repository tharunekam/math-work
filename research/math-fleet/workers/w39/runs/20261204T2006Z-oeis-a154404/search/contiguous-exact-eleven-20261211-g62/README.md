# Consecutive interval with exact minimum eleven indexed representations

W39 generation 62, disjoint extension immediately after generation 61's frontier 50014262730752. Every integer n in [50014262730753,50014263779328] has at least eleven distinct odd prime summands of registered form. Of the 1,048,576 integers, exactly five have fewer than fifteen distinct prime summands; their exact indexed counts are 14,11,14,14,13, respectively. The unique exact minimum of the registered count on this interval is a(50014262874655)=11. This is not a global minimum and not a universal theorem.

The primary and independent algorithms, adapted from the generation 61 sources, use different shift inventories, prime sieve representations and window widths. All 1,706 eligible distinct shifts are available to their fallback scans. Each reports the same five exact sub-15 targets and identical complete distinct-shift lists at those targets. Their other targets have at least 15 verified distinct shifts. Both full base-prime sieves contain 481,237 primes. All 2,111,367 reported fallback prime occurrences (546,592 distinct residuals) were audited with the standard deterministic seven-prime-base Miller--Rabin bound n<341550071728321. All residuals are below that threshold. In addition, every eligible indexed pair at the five low-count targets was exhaustively tested using full trial division through the square root, 8,575 pairs and 42,979,623 prime divisor checks. The attached low-indexed.tsv gives every prime indexed witness and independently reconstructs the exact minimum, with no reliance on Miller--Rabin completeness for these five values. A third JavaScript implementation independently enumerated all five targets and performed the same complete trial divisions, reproducing the exact TSV bytes (Git blob identity).

The initial primary attempt at a uniform lower bound 15 correctly terminated with a failed assertion after printing all five exceptions. It was not a resource failure. Replaced only the final assertion by a check of the five exceptions and minimum eleven, then reran the complete calculation; output and fallback stream were byte-identical to the initial run. Both final programs exited 0. The initial log is identical to primary.log (exit status 1 only on the final assertion). The raw fallback TSV streams are reproducible by the committed sources and archived by SHA-256 rather than uploaded.

Reproduce:
  python3 primary.py > primary.log
  g++ -O3 -std=c++17 -Wall -Wextra -pthread independent.cpp -o independent
  ./independent > independent.log
  node trial-audit.mjs > low-indexed.audit.tsv
  cmp low-indexed.tsv low-indexed.audit.tsv

The exact registered indices are s>=2,t>=1. The known initial 50-trillion verification plus consecutive W39 intervals now extend to 50014263779328, i.e. 14,263,779,328 consecutive integers beyond 50 trillion. The bound eleven and exact minimum apply only to this newly verified interval. No Lean checking or universal positivity claimed.
