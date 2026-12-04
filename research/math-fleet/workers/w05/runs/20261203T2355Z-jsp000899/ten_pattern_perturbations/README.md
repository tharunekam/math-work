# Interrupted discovery search

This directory preserves a discarded discovery attempt, not an exclusion certificate. `make_inputs.py` generates 50,837 rooted one-edge changes of the initial 226 ten-site patterns. `local_eight.cpp` uses exact rational kernel witnesses and modular rank tests on eight-site cards to reject some impossible words. Its monomial dimension is the active number of colors, `q(q+1)(q+2)/6`.

The first run exposed and corrected an implementation assumption that there would always be six active colors. The corrected second run was intentionally interrupted when the independent finite-field lane found both missing patterns and supplied exact real witnesses. Its progress log is incomplete and must not be read as exhaustive. None of the sixteen/seventeen theorem, the complete 228-pattern coverage, or a whole-problem claim depends on this search.

The input is deterministic from the frozen reconstruction and can be regenerated. Full intermediate retained-word streams are omitted from the durable proof package. Their sources and progress logs are saved solely to avoid repeating an unproductive search.
