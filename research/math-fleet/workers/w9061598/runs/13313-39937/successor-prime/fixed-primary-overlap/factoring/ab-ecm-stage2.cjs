"use strict";

function gcd(a, b) {
  while (b) [a,b]=[b,a%b];
  return a<0n ? -a : a;
}

function stage2ECM(N, begin, end, B1, B2, audit=false) {
  if (N<3n || N%2n===0n || ![begin,end,B1,B2].every(Number.isSafeInteger) ||
      begin<6 || end<=begin || B1<211 || B2<=B1) throw Error("bad bounds");
  const start=Date.now(), W=210, sieve=new Uint8Array(B2+1), powers=[], pairs=[], used=new Set();
  let places=0;
  for (let l=2;l<=B2;l++) {
    if (sieve[l]) continue;
    for (let n=l*l;n<=B2;n+=l) sieve[n]=1;
    if (l<=B1) {
      let q=l;
      while (q*l<=B1) q*=l;
      powers.push(q);
    } else {
      places++;
      const k=Math.round(l/W),j=Math.abs(l-k*W),key=k*W+j;
      if (!used.has(key)) { used.add(key); pairs.push([k,j,l]); }
    }
  }
  const mod=x=>{x%=N;return x<0n?x+N:x;};
  function invert(x) {
    let a=N,b=mod(x),u=0n,v=1n;
    while (b) {const q=a/b;[a,b]=[b,a%b];[u,v]=[v,u-q*v];}
    return [a,mod(u)];
  }
  const factors=[],issues=[];
  let curves=0, stage2Curves=0, audited=0, differences=0;
  for (let seed=begin;seed<end;seed++) {
    curves++;
    const s=BigInt(seed),u=mod(s*s-5n),v=4n*s,X=mod(u**3n),Z=mod(v**3n);
    const [g,inv]=invert(16n*X*v);
    if (g!==1n) {
      issues.push([seed,"curve denominator",String(g)]);
      if(g!==N){factors.push(String(g));break;}
      continue;
    }
    const A=mod(mod((v-u)**3n)*mod(3n*u+v)*inv);
    function dbl([x,z]) {
      const a=mod((x+z)**2n),b=mod((x-z)**2n),e=mod(a-b);
      return [mod(a*b),mod(e*mod(b+A*e))];
    }
    function add([x,z],[y,w],[dx,dz]) {
      const a=mod((y-w)*(x+z)),b=mod((y+w)*(x-z));
      return [mod(dz*mod((a+b)**2n)),mod(dx*mod((a-b)**2n))];
    }
    function mul(P,k) {
      if (k===0) return [1n,0n];
      let p=P,q=dbl(P);
      for (const bit of k.toString(2).slice(1)) {
        if(bit==="1"){p=add(p,q,P);q=dbl(q);}
        else{q=add(p,q,P);p=dbl(p);}
      }
      return p;
    }
    let P=[X,Z],skip=false;
    for (let i=0;i<powers.length;i++) {
      P=mul(P,powers[i]);
      if(i%128===127 || i+1===powers.length) {
        const g=gcd(P[1],N);
        if(g!==1n){issues.push([seed,"stage one",i,String(g)]);if(g!==N)factors.push(String(g));skip=true;break;}
      }
    }
    if(factors.length) break;
    if(skip) continue;
    stage2Curves++;
    let k=pairs[0][0];
    const S=mul(P,W), babies=new Map();
    let L=mul(S,k),prev=mul(S,k-1),batch=[],product=1n;
    function flush() {
      const g=gcd(product,N);
      if(g!==1n) {
        issues.push([seed,"stage two",String(g)]);
        if(g<N)factors.push(String(g));
        else for(const t of batch){const f=gcd(t,N);if(f>1n&&f<N&&!factors.includes(String(f)))factors.push(String(f));}
      }
      batch=[];product=1n;
    }
    for (const [n,j,l] of pairs) {
      while(k<n){const next=k===1?dbl(S):add(L,S,prev);prev=L;L=next;k++;}
      if(!babies.has(j))babies.set(j,mul(P,j));
      const b=babies.get(j),delta=mod(L[0]*b[1]-b[0]*L[1]);
      if(audit) {
        const T=mul(P,k*W),d=mod(T[0]*b[1]-b[0]*T[1]);
        if(gcd(delta,N)!==gcd(d,N))throw Error("rolling and direct difference disagree at "+l);
        const x=mul(P,k*W-j),y=mul(P,k*W+j);
        if(gcd(delta,N)!==gcd(x[1]*y[1],N))throw Error("direct scalar check disagrees at "+l);
        audited++;
      }
      product=product*delta%N;batch.push(delta);differences++;
      if(batch.length===256){flush();if(factors.length)break;}
    }
    if(batch.length)flush();
    if(factors.length)break;
  }
  for(const f of factors)if(BigInt(f)<=1n||BigInt(f)>=N||N%BigInt(f))throw Error("invalid divisor");
  return {begin,end,B1,B2,curves,stage2Curves,stage1PrimePowers:powers.length,stage2Primes:places,
    signedPairs:pairs.length,differences,audited,issues,factors,millis:Date.now()-start};
}

module.exports={stage2ECM};
if(require.main===module){
  const [b,begin,end,b1,b2]=process.argv.slice(2).map(Number);
  if(![13313,39937].includes(b))throw Error("usage: node ab-ecm-stage2.cjs b begin end B1 B2");
  console.log(JSON.stringify(stage2ECM((BigInt(b)**64n+1n)/2n,begin,end,b1,b2)));
}
