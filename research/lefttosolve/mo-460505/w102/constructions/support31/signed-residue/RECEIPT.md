# Exact replay receipt

Pinned source affa38f4edb65cf7ca0e12c34ff52d4153258cd7. Source blobs read back and matched local bytes. Run `gzip -dc macw-cert.json.gz > macw-cert.json` then `python verify-signed.py` in this directory. Exit 0, empty stderr. Exact stdout summary: 52 histograms, 2 immediate rank contradictions, 87 admissible rank pairs, 25 excluded rank pairs, 10174 columns; 62 unresolved pairs in 42 histograms.

SHA256 of regenerated unresolved-ranks.json: 28781c4eb02ebe200d038b3b6b42890fc51df69db5b10d071f5d1c37f85e98f4. SHA256 of uncompressed macw-cert.json: e4ab1e3fe851c86383700d5f0fb47ef49e073583098315314cea6853240d61e0. Discovery used LP only to propose integer separators; verification is exact integer arithmetic. Prior 52-histogram coverage also replayed locally. Ten additional histograms excluded completely; root remains open. No Lean acceptance or constructive search reservation changes.
