'use strict';

function multiply(x, y, m) {
  return [(x[0]*y[0]+2*x[1]*y[1])%m,(x[0]*y[1]+x[1]*y[0])%m];
}

function verify() {
  const hits = [];
  for (const [v,z] of [[13,2],[17,8],[19,10],[31,20]]) {
    for (const sign of [-1,1]) {
      // Working modulo 1,440 checks the 160, 3 and 1,440 residue claims together.
      const origin = [v,(sign*z+1440)%1440];
      let pair = origin, exponent = 0;
      do {
        if (pair[1]%160 === 32) hits.push([v,sign*z,exponent,pair[1]]);
        pair = multiply(pair,[17,12],1440);
        exponent++;
        if (exponent > 24) throw Error('Excess period');
      } while (String(origin) !== String(pair));
      if (exponent !== 24) throw Error('Period changed');
    }
  }
  const expected = [[17,-8,6,0],[17,8,2,32],[31,-20,1,32],[31,20,7,0]];
  if (hits.length !== expected.length) throw Error('Unexpected residue');
  for (let i=0; i<hits.length; i++) {
    if (String(hits[i].slice(0,3)) !== String(expected[i].slice(0,3))) throw Error('Wrong seed');
    if (expected[i][3] === 32 ? hits[i][3] !== 32 : hits[i][3]%3 !== 1) throw Error('Wrong residue');
  }
  return hits;
}
module.exports = {verify};
if (require.main === module) console.log(verify());