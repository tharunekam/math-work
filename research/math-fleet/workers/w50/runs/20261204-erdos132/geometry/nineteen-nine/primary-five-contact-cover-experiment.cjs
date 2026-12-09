'use strict';
const {primaryFiveContactEquality} = require('./primary-five-contact-equality.cjs');
const {contactPairs} = require('./primary-cap-contact-pairs.cjs');

// In the H=5 equality case, these seven outsiders give the complete union
// of the diameter and penultimate-distance graphs on all nineteen sites.
function primaryFiveContactCover(n, diameters, rankCount = 9) {
  const equality = primaryFiveContactEquality(n, diameters, rankCount);
  const pairs = [];
  for (let a = 0; a < n; a++) {
    for (let b = a + 1; b < n; b++) pairs.push([a, b]);
  }
  const pairMasks = pairs.map(([a, b]) => (1 << a) | (1 << b));
  const common = equality.groups.flatMap(({center, indices}) =>
    indices.map(edge => ({center, edge, mask: pairMasks[edge]})));
  const exceptional = equality.active
    ? contactPairs(n, diameters).allowed.filter(pair => !pair.common).map(pair => pair.pair)
    : [];
  const exceptionalMasks = exceptional.map(([a, b]) => (1 << a) | (1 << b));
  const diameterMasks = diameters.map(([a, b]) => (1 << a) | (1 << b));
  const independent = [];
  const selections = [];
  const cache = new Map();

  function select(start, chosen, centers) {
    if (chosen.length === 5) {
      selections.push(chosen.slice());
      return;
    }
    for (let index = start; index <= common.length - 5 + chosen.length; index++) {
      const centerBit = 1 << common[index].center;
      if (centers & centerBit) continue;
      chosen.push(index);
      select(index + 1, chosen, centers | centerBit);
      chosen.pop();
    }
  }

  if (equality.active) {
    if (exceptional.length !== 2) throw Error('two exceptional contact pairs required');
    const counts = new Uint8Array(1 << n);
    for (let mask = 1; mask < 1 << n; mask++) {
      counts[mask] = counts[mask >> 1] + (mask & 1);
      if (counts[mask] < 4) continue;
      if (diameterMasks.some(edge => (edge & mask) === edge)) continue;
      independent.push({
        mask,
        size: counts[mask],
        special: exceptionalMasks.some(pair => !(pair & mask)) ? 1 : 0
      });
    }
    select(0, [], 0);
  }

  function catalogue(longest) {
    if (!equality.active || longest.length !== 5) throw Error('five-contact scope required');
    const key = longest.slice().sort((a, b) => a - b).join(',');
    if (cache.has(key)) return cache.get(key);
    const oldEdges = longest.map(edge => pairMasks[edge]);
    const oldIndependent = independent.filter(({mask}) =>
      oldEdges.every(edge => (edge & mask) !== edge));
    const profiles = [];
    const rejected = [];
    for (let index = 0; index < selections.length; index++) {
      const selection = selections[index];
      const witness = oldIndependent.find(({mask, size, special}) =>
        size + special + selection.filter(choice => !(common[choice].mask & mask)).length >= 10);
      if (witness) rejected.push({selection: index, oldMask: witness.mask});
      else profiles.push(index);
    }
    const result = {profiles, rejected};
    cache.set(key, result);
    return result;
  }

  function step(domains) {
    if (domains.length !== 66) throw Error('incorrect twelve-endpoint domain count');
    if (!equality.active) return {ok: true, changed: false};
    const longest = [];
    for (let edge = 0; edge < domains.length; edge++) {
      if (domains[edge] & 128) longest.push(edge);
    }
    if (longest.length !== 5) return {ok: true, changed: false};
    const {profiles} = catalogue(longest);
    const longestSet = new Set(longest);
    const supports = [];
    for (let rank = 2; rank <= 128; rank <<= 1) {
      let mandatory = null;
      for (const index of profiles) {
        const edges = selections[index].map(choice => common[choice].edge);
        if (edges.some(edge => !(domains[edge] & rank) ||
            (longestSet.has(edge) && rank !== 128))) continue;
        if (mandatory === null) mandatory = new Set(edges);
        else for (const edge of mandatory) if (!edges.includes(edge)) mandatory.delete(edge);
      }
      if (mandatory !== null) supports.push({rank, mandatory});
    }
    if (!supports.length) return {ok: false, rule: 'five-contact-two-color-cover'};
    let changed = false;
    for (const {edge} of common) {
      let allowed = 0;
      for (const {rank, mandatory} of supports) {
        allowed |= mandatory.has(edge) ? rank : domains[edge];
      }
      const next = domains[edge] & allowed;
      if (!next) return {ok: false, rule: 'five-contact-two-color-cover'};
      if (next !== domains[edge]) {
        domains[edge] = next;
        changed = true;
      }
    }
    return {ok: true, changed};
  }

  step.active = equality.active;
  step.catalogue = catalogue;
  step.model = {pairs, common, exceptional, independent, selections};
  return step;
}
module.exports = {primaryFiveContactCover};
