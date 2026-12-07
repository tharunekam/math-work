import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {quadraticModels,sparseModels,checkBranches} from './local-models.mjs';
import {cfField,coverPolynomials} from './continued-fractions.mjs';
const c=JSON.parse(readFileSync(new URL('./certificate.json',import.meta.url),'utf8'));
assert.deepEqual(quadraticModels(29),c.quadratic29);
assert.equal(c.quadratic29.length,6);
assert.deepEqual(checkBranches(29),c.localPoints);
for(const [i,m] of [3,4,5].entries()){
  const result=sparseModels(29,m);
  assert.deepEqual(result,c.sparse29[i]);
  assert.deepEqual(result.good,[]);
}
assert.deepEqual(coverPolynomials(7,77),c.finite7);
assert.deepEqual(c.finite7.good,[]);
const p=7,f=cfField(p),{m,su,mu,ad,gd,sqf,all,sc}=f;
const D=[8,10,-1].map(m),G=[-40,-2,5].map(m),F=[64,0,76,0,1].map(m);
const S1=mu(mu(D,su(D,G)),su(mu(D,D),F)),S2=mu(mu(D,su(D,G)),su(mu(D,G),F));
let explicit=0,total=0;
for(let k=3;k<=5;k++)for(const v of all(k))for(let a=1;a<p;a++){
  const A=sc(v,a),r1=sqf(ad(D,A)),r2=sqf(ad(mu(D,D),mu(G,A)));
  total++;
  if(r1.length-gd(r1,S1).length+r2.length-gd(r2,S2).length<=2-k%2)explicit++;
}
const small=coverPolynomials(7,5);
assert.deepEqual({total,explicit,cf:small.norm},c.compare7);
assert.equal(explicit,small.norm);
console.log(JSON.stringify({rationalNumeratorDegrees:[0,5],maximumDegree:73,mod7:small.norm,unrestrictedCF:c.finite7.norm}));
