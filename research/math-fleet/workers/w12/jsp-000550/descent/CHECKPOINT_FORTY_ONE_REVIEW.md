# Checkpoint 41 — quantitative global count and separation

Predecessor 8f3bc0f3bf418df544197394a3a1e06de8b7f776 (C40). Original JSP-000550 / Erdős 677 remains open. No new length-seven coefficient closed.

New work: seven-term/QUANTITATIVE_ROTH.md derives a superpower gap at every candidate height, an unconditional global cardinality bound (<235620000 total disjoint seven-term equal-LCM pairs), and a uniform high-height cardinality bound per coefficient for each odd length. It combines the previous packet growth and effective jet certificates with Evertse's quantitative Roth interval result. Reviewed the author's PDF page 2, including the height convention and all constants. No terminal height is implied by the interval result.

Exact replay: python3 seven-term/c41-roth-check.py. Executed locally, exit 0, stdout recorded as seven-term/c41-roth-output.json. SHA-256 of script df13eef71ff56477af289af347dcb43c9918f31935536bb6e46787a033af4de2; SHA-256 of stdout 90ae17d1915f3f565720caaa645bfda645a9bdee8dceb9d1d45dcb98370a127c. The proof uses the immutable predecessor's results without rerunning its exhaustive checks. No separate research-agent or Lean verification. Browser connector failed because the originating browser context is unavailable; native Magma, PARI and Lean unavailable here. Planner-equivalent guarded CAS logic used rather than executing the Python CLI. No shared toolchain mutation.

The exact official awards catalog blob 1adf510bd9492acb7caf72ffc7c29900be1f45c8 continues to list JSP-000550 open, Lean proof No, eligible No. Original issue #59 remains open; no submission, acceptance, or payment claimed.

See C41_GLOBAL_METHOD_LIMITS.md for unresolved global methods. Do not restart old finite searches or the exhausted grid-supported map strategy.
