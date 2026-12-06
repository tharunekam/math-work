'use strict';
// Extend the exact published group checker to the ten higher heights.
const {verifyRow}=require('./verify-resonant-generic-groups.cjs');
const factorPrimes=[[33,131,67,107,53],[35,97,97,107,97],[37,113,73,109,53],[39,113,67,59,53],[41,103,127,53,53],[43,71,61,103,53],[45,137,107,113,53],[47,107,113,79,53],[49,101,59,109,53],[51,79,71,113,59]];
const rows=factorPrimes.map(verifyRow);
console.log(JSON.stringify({field:'Q(T)',freeBasis:['P0','PH','L'],torsion:'C2 x C2',rows},null,2));
