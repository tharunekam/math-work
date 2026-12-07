# Continuing five-input coverage

The previously archived five-input checkpoint contains all candidate rows and the full all-height cover. Each range file records indexed exact results for the cover in that checkpoint. Ranges include their lower endpoint and exclude their upper endpoint. The complete range for the theorem is 0 through 2518.

The first 575 results are in [five-input-extension.json](../five-input-extension.json). The next 250 are in [fields-0575-0824.json](fields-0575-0824.json). An earlier isolated V8 computation reached 1505 results before its volatile runtime was replaced. Each archived successor range is regenerated from the durable source and cover.

The original production modules are single-orbit-exponent-sieve.mjs and balanced-pell-orbits.mjs in projective-grids. Each receipt uses prime cap 65000, stage cap 850, node cap 100000, and disables the cubic bound. The standalone verifier recomputes every selected field and each complete output with the unchanged production method. Its use of firstIndex solely selects the first field. [verify-range.mjs](verify-range.mjs)

Generation uses an exact arithmetic-equivalent implementation of Euler's finite-field criterion in which all integer products are below 65000 squared. It also caches the prime table for each fixed cap. Fifteen complete records matched the unchanged prior production implementation byte for byte before the continuing computation began. The complete proof remains in progress until every cover system and every surviving five-set has been checked.
