"use strict";
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function lcm(a,b){return a/gcd(a,b)*b;}
function primeFactors(n){
  const out=[];
  for(let p=2;p*p<=n;++p)if(n%p===0){
    out.push(p);while(n%p===0)n/=p;
  }
  if(n>1)out.push(n);
  return out;
}
function ratio(a,b){const g=gcd(a,b);return [(a/g).toString(),(b/g).toString()];}
function replay(X,k){
  const H=X*X, K=BigInt(k);
  const J=Array(H+1).fill(0n),S=Array(H+1).fill(0n),bins=new Map();
  let den=1n,meanDen=1n,checked=0;
  for(let h=1;h<=H;++h){
    let t=BigInt(h)**K;
    for(const p of primeFactors(h)){const q=BigInt(p)**K;t=t/q*(q-1n);}
    J[h]=t;
    for(let v=h;v<=H;v+=h)S[v]+=t;
    if(S[h]!==BigInt(h)**K)throw Error("Jordan divisor identity");
    if(h<=X)meanDen=lcm(meanDen,J[h]**2n);
    if(h>X/2&&h<=X){
      den=lcm(den,BigInt(h)**K);
      let b=0,c=t;
      while(c*2n<=BigInt(h)**K){++b;c*=2n;}
      if(!bins.has(b))bins.set(b,[]);
      bins.get(b).push(h);
    }
    ++checked;
  }
  let U=0n;
  for(let d=1;d<=X;++d)U+=BigInt(d)**(2n*K)*(meanDen/(J[d]**2n));
  let euNum=BigInt(X),euDen=1n;
  for(let p=2;p<=X;++p)if(primeFactors(p)[0]===p){
    const P=BigInt(p),q=P**K;
    const denom=P*(q-1n)**2n;
    euNum*=denom+q*q-(q-1n)**2n;euDen*=denom;
  }
  if(U*euDen>euNum*meanDen)throw Error("Euler average");
  const loads=Array(H+1).fill(0n);
  for(let d=Math.floor(X/2)+1;d<=X;++d)for(let h=d;h<=H;h+=d)
    loads[h]+=J[d]*(den/(BigInt(d)**K));
  let V=0n;
  for(let h=1;h<=H;++h){
    if(loads[h]*(BigInt(X)**K)>den*((2n*BigInt(h))**K))
      throw Error("quotient bound");
    if(loads[h]>V)V=loads[h];
  }
  const results=[];
  for(const [i,ds]of bins){
    const count=new Uint16Array(H+1);
    for(const d of ds)for(let h=d;h<=H;h+=d)++count[h];
    let cap=0;for(const v of count)cap=Math.max(cap,v);
    if(BigInt(cap)**2n*BigInt(ds.length)*den**2n*meanDen>4n*U*V**2n)
      throw Error("weighted class bound");
    results.push([i,ds.length,cap]);
  }
  return {X,k,H,identitiesChecked:checked,classes:results,V:ratio(V,den)};
}
function main(){return {trials:[[12,1],[31,2],[59,1],[97,1],[127,2],[151,1]].map(a=>replay(...a))};}
if(require.main===module)process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports={replay};
