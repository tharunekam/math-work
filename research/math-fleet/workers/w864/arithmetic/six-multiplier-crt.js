'use strict';

function mod(a,m) { const r=a%m; return r<0n?r+m:r; }
function inverse(a,m) {
  let a0=a,a1=m,b0=1n,b1=0n;
  while(a1!==0n) {
    const q=a0/a1;
    [a0,a1]=[a1,a0-q*a1]; [b0,b1]=[b1,b0-q*b1];
  }
  if(a0!==1n) throw Error('non-unit');
  return mod(b0,m);
}
function power(a,e,m) {
  let r=1n;
  while(e) {
    if(e&1n) r=r*a%m;
    a=a*a%m;e>>=1n;
  }
  return r;
}
function oddRoots(p) {
  const roots=[];
  for(let x=1;x<p;++x) {
    const k=6*x%p,s=k*k%p;
    if(s*s%p===p-1) roots.push(BigInt(x));
  }
  if(roots.length!==4) throw Error('four roots expected');
  return roots;
}
function exceptional(primes,maxChosen,firstIndex=0,lastIndex=primes.length-1) {
  const P=primes.map(BigInt),roots=primes.map(oddRoots),limit=33333333333n;
  const r={maxChosen,firstIndex,lastIndex,subsets:0,classes:0,largeCandidates:[],hits:[]};
  function examine(indices,D) {
    if(D<=limit) return;
    ++r.subsets;
    const terms=indices.map(i=>{
      const m=D/P[i],coefficient=m*inverse(m%P[i],P[i]);
      return roots[i].map(t=>t*coefficient%D);
    });
    function walk(j,total) {
      if(j<terms.length) {
        for(const v of terms[j]) walk(j+1,total+v);
        return;
      }
      ++r.classes;
      const L=total%D;
      if(L<=limit || (D-1n)%L!==0n) return;
      const k=6n*L,n=k**4n+1n;
      if(n%D!==0n || D===n) throw Error('factor check failed');
      const residue=power(3n,n-1n,n);
      r.largeCandidates.push({L:L.toString(),D:D.toString(),k:k.toString(),
        bases:indices.map(i=>primes[i]),residue:residue.toString()});
      if(residue===1n) r.hits.push(k.toString());
    }
    walk(0,0n);
  }
  function choose(indices,next,D) {
    if(indices.length) examine(indices,D);
    if(indices.length===maxChosen) return;
    for(let i=next;i<primes.length;i++) choose([...indices,i],i+1,D*P[i]);
  }
  for(let i=firstIndex;i<=lastIndex;i++) choose([i],i+1,P[i]);
  return r;
}

function smallPrimeBasis(bound) {
  const sieve=new Uint8Array(bound+1),basis=[],R=3n**1296n-1n;
  for(let p=2;p<=bound;p++) {
    if(sieve[p]) continue;
    if(p*p<=bound) for(let j=p*p;j<=bound;j+=p) sieve[j]=1;
    if(p%8===1 && R%BigInt(p)===0n) {
      if(R%(BigInt(p)**2n)===0n) throw Error('repeated prime power');
      basis.push(p);
    }
  }
  return basis;
}
if(require.main===module) {
  const first=smallPrimeBasis(10000000);
  console.log(JSON.stringify({basis:first,report:exceptional(first,5)},null,2));
}
