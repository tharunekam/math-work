import {buildRationalPointPool} from '../projective-grids/rational-origin-search.mjs';
import {root} from '../projective-grids/two-marked-family.mjs';

function gcd(a,b){
  if(a<0n)a=-a;if(b<0n)b=-b;
  while(b)[a,b]=[b,a%b];
  return a;
}
function normalize(value,den){const d=gcd(value,den);return [value/d,den/d];}

function modpow(base,exponent,modulus) {
  let result=1n;
  for(base%=modulus;exponent;exponent>>=1n,base=base*base%modulus)
    if(exponent&1n) result=result*base%modulus;
  return result;
}

function verifyPrime(n,book,done) {
  if(done.has(n))return;
  if(n<=1000000n){
    if(n<2n)throw Error('Invalid prime');
    for(let p=2n;p*p<=n;p++)if(n%p===0n)throw Error('Composite in factor table');
  }else{
    const proof=book.primes[String(n)];
    if(!proof)throw Error('Missing prime proof for '+n);
    const factors=proof.factors.map(BigInt);
    if(factors.reduce((a,b)=>a*b,1n)!==n-1n)throw Error('Lucas factorization');
    for(const q of new Set(factors)){
      verifyPrime(q,book,done);
      const pair=proof.witnesses.find(row=>BigInt(row[0])===q);
      if(!pair)throw Error('Missing Lucas witness');
      const w=BigInt(pair[1]);
      if(modpow(w,n-1n,n)!==1n||gcd(modpow(w,(n-1n)/q,n)-1n,n)!==1n)
        throw Error('Invalid Lucas witness');
    }
  }
  done.add(n);
}

function* candidateQuotients(N,D,q,limit,book){
  const g=gcd(N,q*D),m=N/g,l=q*D/g;
  if(limit<1000000n || !book.factorizations[String(m)] || !book.factorizations[String(m-l)]) {
    if(limit>50000000n)throw Error('Large unfactored interval');
    for(let k=2n;k<=limit;k++)yield k;
    return;
  }
  const factors=new Map(),done=new Set();
  for(const input of [m,m-l]){
    const ff=book.factorizations[String(input)].map(BigInt);
    if(ff.reduce((a,b)=>a*b,1n)!==input)throw Error('Incomplete factorization');
    for(const prime of ff){verifyPrime(prime,book,done);factors.set(prime,(factors.get(prime)||0)+1);}
  }
  let ds=[1n];
  const high=m-2n*l,low=m-limit*l;
  for(const [p,e] of factors){
    const old=ds;ds=[];
    for(let i=0,power=1n;i<=e&&power<=high;i++,power*=p)
      for(const a of old) if(a*power<=high)ds.push(a*power);
  }
  for(const d of ds) if(d>=low&&(m-d)%l===0n)yield (m-d)/l;
}

export function retainSix(model,radius,book) {
  const [a,b,c]=model.abc.map(BigInt),product=a*b*c;
  const pts=[[0n,product],...model.marks.map(([x,y])=>[BigInt(x)*product,BigInt(y)*product])];
  const pool=buildRationalPointPool([-a*b,-a*c,-b*c],pts,radius);
  return screenPool(pool,model.abc,radius,book);
}

export function screenPool(pool,abc,radius,book) {
  const [r,s,t]=pool.roots.map(BigInt).sort((a,b)=>a<b?-1:1);
  const values=pool.values.map(q=>q.map(BigInt)), k0=gcd(s-r,t-r),p=(s-r)/k0,q=(t-r)/k0;
  const charts=new Map();let anchors=0,quotients=0,squareCharts=0;
  // If a chart retains six positive marks, at least one of them is outside
  // the five largest coordinates of the source pool.
  for(const [val,den] of values.slice(0,-5)){
    const [N,D]=normalize(val-r*den,den*k0);
    if(N<=q*D||q*(q-p)*D*D>=p*N)continue;
    const limit=(N-1n)/(q*D);
    if(limit<2n)continue;
    ++anchors;
    for(const k of candidateQuotients(N,D,q,limit,book)){
      ++quotients;
      const dj=N-p*D*k, fromJ=k*(N-p*D);
      if(fromJ%dj)continue;
      const dl=N-q*D*k,fromL=k*(N-q*D);
      if(fromL%dl)continue;
      const j=fromJ/dj, ell=fromL/dl;
      if(root(k*j*ell)**2n!==k*j*ell)continue;
      ++squareCharts;
      const divisor=gcd(k-1n,gcd(j-1n,ell-1n));
      const coeff=[k-1n,j-1n,ell-1n].map(v=>v/divisor),key=coeff.join(',');
      if(charts.has(key))continue;
      const origin=normalize(r*D*k+k0*N,D*k);
      const step=normalize(k0*N*(k-1n),D*k*divisor);
      const marks=[];
      for(const [v,w] of values){
        const top=(v*origin[1]-origin[0]*w)*step[1],bottom=w*origin[1]*step[0];
        if(top<=0n||top%bottom)continue;
        const x=top/bottom,Y=coeff.reduce((n,z)=>n*(1n+z*x),1n),y=root(Y);
        if(y*y!==Y)throw Error('Chart identity');
        marks.push([String(x),String(y)]);
      }
      if(!marks.some(([v])=>BigInt(v)===divisor))throw Error('Lost anchor');
      charts.set(key,{coefficients:coeff.map(String),marks});
    }
  }
  return {abc,radius,coordinates:values.length,eligible_anchors:anchors,
    quotients,square_charts:squareCharts,distinct_charts:charts.size,
    largest_retained:Math.max(0,...Array.from(charts.values(),x=>x.marks.length)),
    at_least_four:[...charts.values()].filter(x=>x.marks.length>=4)};
}

import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';

if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
  const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
  const models=read('./positive-chart-sources.json');
  const factors=read('./positive-chart-factors.json');
  const expected=read('./positive-chart-results.json');
  const results=models.map(model=>retainSix(model,8,factors));
  assert.deepEqual(results,expected);
  console.log('Verified',results.length,'source curves and all retained marks.');
}
