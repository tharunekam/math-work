const { check } = require('./sparse-block.js');
const fs = require('node:fs');
const cases = [[201,true,1],[382,false,3],[643,true,1]];
const n = Number(process.argv[2]);
if (!Number.isInteger(n) || !cases[n]) throw Error('unknown case');
const [j,ordinary,R] = cases[n];
const out = { j, ordinary, R, attempts: [], complete: false };
for (const [maxNodes,maxExponent] of [[650000,1500],[1800000,2900],[5000000,5300]]) {
  const result = check(j,ordinary,R,maxNodes,maxExponent);
  out.attempts.push({maxNodes,maxExponent,result});
  out.complete = result.open===0 && result.zero_residue===0;
  fs.writeFileSync('deep-result-'+j+'.json', JSON.stringify(out,null,2)+'\n');
  console.log(JSON.stringify(out.attempts.at(-1)));
  if (out.complete) break;
}
if (!out.complete) process.exitCode = 2;
