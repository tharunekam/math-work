function normalizedBound(p,q,k) {
  p=BigInt(p);q=BigInt(q);let num=1n,den=1n,nodes=0,maxDepth=0;
  const pp=[1n],qq=[1n];
  function powers(d){while(pp.length<=d){pp.push(pp.at(-1)*p);qq.push(qq.at(-1)*q);}}
  function visit(n,d,left) {
    nodes++;maxDepth=Math.max(maxDepth,d);const abs=n<0n?-n:n;
    if(abs*den<num*2n*pp[d]){num=abs;den=2n*pp[d];}
    if(!left)return;
    let lift=n;
    for(let j=d;;j++) {
      powers(j);
      if(2n*BigInt(left)*qq[j] <= (lift<0n?-lift:lift))break;
      for(const sign of [-1n,1n]){const v=lift+sign*qq[j];if(v!==0n)visit(v,j,left-1);}
      lift*=p;
    }
  }
  visit(1n,0,k-1);
  function gcd(a,b){return b?gcd(b,a%b):a;}
  const g=gcd(num,den);return {p:Number(p),q:Number(q),terms:k,numerator:String(num/g),denominator:String(den/g),nodes,maxGap:maxDepth};
}

const certificate=normalizedBound(3,2,6);
const lo=BigInt(certificate.numerator), hi=BigInt(certificate.denominator);
let cutoff=0;
while(lo*3n**BigInt(cutoff)<=3n*hi*2n**BigInt(cutoff))cutoff++;
const values=Array.from({length:cutoff},(_,n)=>3n**BigInt(n)/2n**BigInt(n));
function finiteTail(first) {
  const sums=new Map();
  for(let i=first;i<cutoff;i++)for(let j=i;j<cutoff;j++)for(let k=j;k<cutoff;k++) {
    const v=values[i]+values[j]+values[k];
    if(sums.has(v))return {first,collision:[sums.get(v),[i,j,k]],sum:String(v)};
    sums.set(v,[i,j,k]);
  }
  return {first,distinctTripleSums:sums.size};
}
const good=finiteTail(11),bad=finiteTail(10);
if(cutoff!==38||good.distinctTripleSums!==3654||bad.sum!=='128085')throw Error('certificate mismatch');
console.log(JSON.stringify({base:'3/2',certificate,cutoff,good,bad},null,2));
