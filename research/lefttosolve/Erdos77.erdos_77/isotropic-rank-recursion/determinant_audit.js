'use strict';

// Every binary square matrix through order four is included. Projective
// planes test a growing number of independent lost rows at the same prime.
function determinant(matrix) {
  const a=matrix.map(row=>row.map(BigInt));
  const n=a.length;
  let sign=1n, previous=1n;
  for(let j=0;j<n-1;j++) {
    let pivot=j;
    while(pivot<n && a[pivot][j]===0n) pivot++;
    if(pivot===n) return 0n;
    if(pivot!==j) { [a[j],a[pivot]]=[a[pivot],a[j]]; sign=-sign; }
    const x=a[j][j];
    for(let i=j+1;i<n;i++) {
      for(let h=j+1;h<n;h++) {
        const v=x*a[i][h]-a[i][j]*a[j][h];
        if(v%previous!==0n) throw Error('inexact Bareiss division');
        a[i][h]=v/previous;
      }
      a[i][j]=0n;
    }
    previous=x;
  }
  return n ? sign*a[n-1][n-1] : 1n;
}
function rankMod(matrix,p) {
  const a=matrix.map(row=>row.slice());
  const n=a.length;
  let r=0;
  for(let j=0;j<n && r<n;j++){
    let i=r;
    while(i<n && a[i][j]===0) i++;
    if(i===n) continue;
    [a[r],a[i]]=[a[i],a[r]];
    let inv=1;
    while((inv*a[r][j])%p!==1) inv++;
    for(i=r+1;i<n;i++){
      const c=(a[i][j]*inv)%p;
      if(!c) continue;
      for(let h=j;h<n;h++) a[i][h]=(a[i][h]-c*a[r][h])%p;
      for(let h=j;h<n;h++) if(a[i][h]<0) a[i][h]+=p;
    }
    r++;
  }
  return r;
}
const primes=[2,3,5,7,11,13,17,19];
let nonzero=0,matrices=0,rankTests=0;
const loss={};
function test(a,expected) {
  const n=a.length, s=BigInt(n);
  const d=determinant(a);
  matrices++;
  if(!d) return;
  nonzero++;
  const magnitude=d>0n?d:-d;
  if(4n**s*magnitude**2n>(s+1n)**(s+1n)) throw Error('bordered Hadamard');
  let product=1n;
  const ranks={};
  for(const p of primes) {
    const r=rankMod(a,p);
    ranks[p]=r;
    const deficiency=n-r;
    if(deficiency) loss[p]=(loss[p]||0)+1;
    product*=BigInt(p)**BigInt(deficiency);
    rankTests++;
  }
  if(magnitude%product!==0n) throw Error('simultaneous prime-power divisibility');
  if(expected){
    if(!ranks[expected.p] || ranks[expected.p]!==expected.rank || magnitude!==expected.det)
      throw Error('projective plane rank or determinant');
    return {p:expected.p,order:n,rank:ranks[expected.p],deficiency:n-ranks[expected.p],
      absoluteDeterminant:String(magnitude),jointDivisor:String(product)};
  }
}
for(let n=1;n<=4;n++) for(let mask=0;mask<2**(n*n);mask++)
  test(Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>(mask>>>(i*n+j))&1)));
let seed=715873369;
function random(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;}
for(let n=5;n<=24;n++) for(let trial=0;trial<24;trial++)
  test(Array.from({length:n},()=>Array.from({length:n},()=>random()>>>31)));
function projectivePlane(p) {
  const q=[];
  for(let i=0;i<p;i++) for(let j=0;j<p;j++) q.push([1,i,j]);
  for(let j=0;j<p;j++) q.push([0,1,j]);
  q.push([0,0,1]);
  return q.map(x=>q.map(y=>Number((x[0]*y[0]+x[1]*y[1]+x[2]*y[2])%p===0)));
}
const projectivePlanes=[2,3,5,7,11].map(p=>{
  const n=p*p+p+1;
  return test(projectivePlane(p),{p,rank:(n+1)/2,det:BigInt(p+1)*BigInt(p)**BigInt((n-1)/2)});
});
console.log(JSON.stringify({exhaustiveBinaryOrders:[1,2,3,4],randomSamples:480,seed:715873369,
  matrices,nonzero,rankTests,loss,projectivePlanes},null,2));
