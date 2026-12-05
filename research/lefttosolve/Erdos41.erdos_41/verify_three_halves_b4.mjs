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

const certificate8=normalizedBound(3,2,8),certificate3=normalizedBound(3,2,3);
function cutoff(c,delta){
  let n=0;
  while(BigInt(c.numerator)*3n**BigInt(n)<=BigInt(delta)*BigInt(c.denominator)*2n**BigInt(n))n++;
  return n;
}
const maxBound=cutoff(certificate8,4),remainderBound=cutoff(certificate3,4);
const values=Array.from({length:maxBound},(_,i)=>3n**BigInt(i)/2n**BigInt(i));
function test(m){
  const sums=new Map();
  for(let i=m;i<maxBound;i++)for(let j=i;j<maxBound;j++)
    for(let k=j;k<maxBound;k++)for(let l=k;l<maxBound;l++){
      const indices=[i,j,k,l],s=indices.reduce((a,n)=>a+values[n],0n);
      const old=sums.get(s);
      if(old)return {first:m,collision:[old,indices],values:[old,indices].map(r=>r.map(t=>String(values[t]))),sum:String(s)};
      sums.set(s,indices);
    }
  return {first:m,distinctQuadrupleSums:sums.size};
}
const good=test(21),bad=test(20);
if(maxBound!==54||remainderBound!==14||good.distinctQuadrupleSums!==58905||bad.sum!=='1010537')throw Error('unexpected result');
console.log(JSON.stringify({base:'3/2',order:4,certificate8,certificate3,maxBound,remainderBound,good,bad},null,2));
