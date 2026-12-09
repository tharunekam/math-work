'use strict';
const {contactPairs} = require('./primary-cap-contact-pairs.cjs');
const {separationWitness} = require('./primary-endpoint-minimum-gap.cjs');
const {largestInducedMatching} = require('./induced-diameter-gaps.cjs');

// The caller supplies the complete diameter endpoint set in the ambient
// nineteen-site, nine-distance, at-most-one-rare configuration.
// The ordinary exclusion and its formal transport obligations are recorded
// in primary-five-contact-excluded.md.
function primaryFiveContactExclusion(n, diameters, rankCount = 9) {
  if (n !== 12 || rankCount !== 9) {
    throw Error('twelve primary endpoints and nine global ranks required');
  }
  const eligible = diameters.length === 11 &&
    contactPairs(n, diameters).noncommon === 2 &&
    Boolean(separationWitness(n, diameters));
  const matching = eligible ? largestInducedMatching(diameters) : [];
  const active = eligible && matching.length >= 3;
  function step(domains) {
    if (domains.length !== 66) throw Error('incorrect endpoint domain count');
    if (!active) return {ok: true};
    const possible = domains.filter(mask => mask & 128).length;
    return possible <= 5
      ? {ok: false, rule: 'five-contact-minimum-frequency'}
      : {ok: true};
  }
  step.active = active;
  step.matching = matching;
  return step;
}
module.exports = {primaryFiveContactExclusion};
