'use strict';

function gcd(a,b) {
  if (a<0n) a=-a;
  if (b<0n) b=-b;
  while (b) [a,b]=[b,a%b];
  return a;
}

function rational(n,d=1n) {
  if (d===0n) throw Error('Zero denominator');
  if (d<0n) { n=-n; d=-d; }
  const common=gcd(n,d);
  return [n/common,d/common];
}

function rationalGcd(left,right) {
  const [a,b]=left, [c,d]=right;
  return [gcd(a,c),b/gcd(b,d)*d];
}

function compatibleSubsets(pool, size=6) {
  const [r,s,t]=pool.roots.slice().sort((a,b)=>a<b?-1:1);
  const scale=gcd(s-r,t-r), p=(s-r)/scale, q=(t-r)/scale;
  const points=[];
  for (const [value,den] of pool.values) {
    const coordinate=rational(value-r*den,den*scale);
    const [n,d]=coordinate;
    if (n>2n*q*d && q*(q-p)*d*d<p*n) points.push(coordinate);
  }
  const counts=Array(size+1).fill(0), terminal=[];
  function visit(start,selected,first,second) {
    counts[selected.length]++;
    if (selected.length===size) {
      terminal.push({selected:selected.slice(),first:first.map(String),second:second.map(String)});
      return;
    }
    for (let i=start;i<points.length;i++) {
      const [n,d]=points[i];
      const nextFirst=rationalGcd(first,[n,d]);
      if (nextFirst[0]<=q*nextFirst[1]) continue;
      const nextSecond=rationalGcd(second,[n-p*d,d]);
      if (nextSecond[0]<=(q-p)*nextSecond[1]) continue;
      selected.push(i);
      visit(i+1,selected,nextFirst,nextSecond);
      selected.pop();
    }
  }
  visit(0,[],[0n,1n],[0n,1n]);
  return {counts,terminal,points,roots:[r,p,q]};
}
module.exports={gcd,rational,compatibleSubsets};
