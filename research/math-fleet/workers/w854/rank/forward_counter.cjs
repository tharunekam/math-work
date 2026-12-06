"use strict";
// Lehmer prime counting. pi(n) counts primes at most n; the registered
// Nat.primeCounting' counts primes strictly below its input.
function primeCounter(limit=1000000){
  const composite=new Uint8Array(limit+1),pi=new Uint32Array(limit+1),primes=[];
  for(let i=2;i<=limit;i++){
    if(!composite[i]){primes.push(i);if(i*i<=limit)for(let j=i*i;j<=limit;j+=i)composite[j]=1;}
    pi[i]=primes.length;
  }
  const cache=new Map(),small=new Map();
  function phi(x,s){
    if(!s)return x;if(s===1)return x-Math.floor(x/2);
    if(!x)return 0;
    if(x<=limit&&primes[s-1]>=x)return 1;
    if(x<=limit&&primes[s-1]**2>x)return pi[x]-s+1;
    const key=x*128+s;
    if(s<64&&x<1e6&&small.has(key))return small.get(key);
    const v=phi(x,s-1)-phi(Math.floor(x/primes[s-1]),s-1);
    if(s<64&&x<1e6)small.set(key,v);
    return v;
  }
  function root(x,k){let n=Math.floor(x**(1/k));while((n+1)**k<=x)n++;while(n**k>x)n--;return n;}
  function count(x){
    if(x<2)return 0;if(x<=limit)return pi[x];if(cache.has(x))return cache.get(x);
    if(Math.sqrt(x)>limit)throw Error("Sieve too small for Lehmer input");
    const a=count(root(x,4)),b=count(root(x,2)),c=count(root(x,3));
    let v=phi(x,a)+(b+a-2)*(b-a+1)/2;
    for(let i=a;i<b;i++){
      const w=Math.floor(x/primes[i]);v-=count(w);
      if(i<c){const end=count(root(w,2));for(let j=i;j<end;j++)v-=count(Math.floor(w/primes[j]))-j;}
    }
    cache.set(x,v);return v;
  }
  return count;
}
function chain(k,target,count){
  const rows=[];let a=1;
  for(let i=0;i<850&&a<target;i++){
    const argument=Math.max(0,k*(a+1322164)-20868473),rank=count(argument-1);
    const next=Math.max(a,Math.min(1748116320732,rank+1));
    if(next===a)throw Error("Rank path stabilizes below target");
    rows.push({iteration:i+1,a,argument,pi_inclusive_endpoint:argument-1,rank,next});a=next;
  }
  if(a<target)throw Error("Insufficient iteration depth");
  return rows;
}
module.exports={primeCounter,chain};
