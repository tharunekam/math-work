'use strict';

const D=391632555001n;
function modPower(base,e,n) {
  let r=1n;
  for(const b of e.toString(2)) {
    r=r*r%n;
    if(b==='1') r=r*base%n;
  }
  return r;
}
function trialFactor(value) {
  const factors=[];
  for(let p=2n;p*p<=value;p+=(p===2n?1n:2n)) {
    if(value%p) continue;
    let exponent=0;
    while(value%p===0n) { ++exponent; value/=p; }
    factors.push([p,exponent]);
  }
  if(value>1n) factors.push([value,1]);
  return factors;
}
function screen() {
  const ds=trialFactor(D), factors=trialFactor(2n*D-1n);
  if(ds.length!==1 || ds[0][0]!==D || ds[0][1]!==1) throw Error('D is composite');
  const E=32636046250n;
  const target=D-modPower(5n,4n*(D-2n),D);
  const results=[];
  for(const [l,multiplicity] of factors) {
    const lhs=modPower(l,4n*E,D), rhs=modPower(target,E,D);
    if(lhs!==1n || rhs===1n) throw Error('Order separation failed');
    results.push({prime:l.toString(),multiplicity,lhs:lhs.toString(),rhs:rhs.toString()});
  }
  return {D:D.toString(),E:E.toString(),target:target.toString(),results};
}
module.exports={screen};
if(require.main===module) console.log(JSON.stringify(screen()));
