'use strict';
const {contactPairs} = require('./primary-cap-contact-pairs.cjs');

// The caller supplies the full primary endpoint set of a hypothetical
// nineteen-site, nine-distance board with at most one rare distance.
function primaryPenultimateFrequency(n, diameters, rankCount = 9) {
 if (!Number.isInteger(n) || n < 1 || n > 19 || rankCount !== 9) {
  throw Error('the frequency bound requires the nineteen-site nine-distance scope');
 }
 const key = (a,b) => a < b ? a*n+b : b*n+a;
 const diameterSet = new Set(diameters.map(([a,b]) => key(a,b)));
 let inducedPair = false;
 for (let i = 0; i < diameters.length; i++) {
  const [a,b] = diameters[i];
  for (let j = i+1; j < diameters.length; j++) {
   const [c,d] = diameters[j];
   if (new Set([a,b,c,d]).size !== 4) continue;
   if ([[a,c],[a,d],[b,c],[b,d]].every(([u,v]) => !diameterSet.has(key(u,v)))) {
    inducedPair = true;
   }
  }
 }
 // An induced pair of diameters gives D^2 <= 2 L^2 < 3 L^2.
 const outsiders = 19-n;
 const noncommonPairs = inducedPair ? contactPairs(n,diameters).noncommon : outsiders;
 const twoContactLimit = Math.min(outsiders,noncommonPairs);
 const minimum = inducedPair ? Math.max(0,20-2*outsiders-Math.floor(twoContactLimit/2)) : 0;
 const penultimate = 1 << (rankCount-2);
 function step(domains) {
  if (domains.length !== n*(n-1)/2) throw Error('incorrect endpoint domain count');
  if (!minimum) return {ok:true,changed:false};
  const possible = [];
  for (let e = 0; e < domains.length; e++) if (domains[e] & penultimate) possible.push(e);
  if (possible.length < minimum) return {ok:false,rule:'primary-penultimate-frequency'};
  let changed = false;
  if (possible.length === minimum) for (const e of possible) {
   if (domains[e] !== penultimate) {
    domains[e] = penultimate;
    changed = true;
   }
  }
  return {ok:true,changed};
 }
 step.minimum = minimum;
 return step;
}
module.exports = {primaryPenultimateFrequency};
