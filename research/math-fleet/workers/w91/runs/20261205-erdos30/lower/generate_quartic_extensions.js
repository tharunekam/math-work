"use strict";
// Generate finite certificates in quadratic extensions of residual nonprime
// fields. The base polynomial is certified by a root of order q-1.
const fs=require('node:fs');
const rows=JSON.parse(fs.readFileSync(0,'utf8'));
function primes(n){
  const factors=[];
  for(let p=2;p*p<=n;p+=(p===2?1:2)) if(n%p===0){
    factors.push(p); do{n/=p;}while(n%p===0);
  }
  if(n>1)factors.push(n);
  return factors;
}
function ring(q,p,k,coeff){
  const powers=[1];
  for(let i=1;i<=k;i++)powers.push(powers.at(-1)*p);
  const digits=x=>Array.from({length:k},(_,i)=>Math.floor(x/powers[i])%p);
  const mod=x=>(x%p+p)%p;
  function add(x,y) {
    if(p===2)return x^y;
    if(k===2)return (x%p+y%p)%p+p*((Math.floor(x/p)+Math.floor(y/p))%p);
    let z=0;for(let i=0;i<k;i++){z+=powers[i]*((x%p+y%p)%p);x=Math.floor(x/p);y=Math.floor(y/p);}return z;
  }
  function neg(x){
    if(p===2)return x;
    if(k===2)return mod(-x%p)+p*mod(-Math.floor(x/p));
    let z=0;for(let i=0;i<k;i++){z+=powers[i]*mod(-(x%p));x=Math.floor(x/p);}return z;
  }
  const sub=(x,y)=>add(x,neg(y));
  function mul(x,y){
    if(!x||!y)return 0;
    if(k===2){
      const a=x%p,b=Math.floor(x/p),d=y%p,e=Math.floor(y/p);
      return mod(a*d+b*e*coeff[0])+p*mod(a*e+b*d+b*e*coeff[1]);
    }
    if(p===2){
      let z=0;
      const lower=coeff.reduce((a,b,i)=>a+(b<<i),0);
      while(y){if(y&1)z^=x;y>>>=1;x<<=1;if(x&q)x^=q|lower;}
      return z;
    }
    const a=digits(x),b=digits(y),c=Array(2*k-1).fill(0);
    for(let i=0;i<k;i++)for(let j=0;j<k;j++)c[i+j]+=a[i]*b[j];
    for(let i=2*k-2;i>=k;i--){const v=mod(c[i]);for(let j=0;j<k;j++)c[i-k+j]+=v*coeff[j];}
    let z=0;for(let i=0;i<k;i++)z+=powers[i]*mod(c[i]);return z;
  }
  function pow(x,n){
    let z=1;while(n){if(n%2)z=mul(z,x);n=Math.floor(n/2);if(n)x=mul(x,x);}return z;
  }
  return {add,sub,neg,mul,pow,digits};
}
function solve(q,p,k){
  let seed=(q^0x3292ab93)>>>0;
  function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n);}
  const baseFactors=primes(q-1);
  const M=q*q-1, fs=[...new Set([...baseFactors,...primes(q+1)])];
  let R,coeff;
  for(;;){
    coeff=Array.from({length:k},()=>random(p));
    if(!coeff[0])continue;
    R=ring(q,p,k,coeff);
    if(R.pow(p,q-1)===1 && baseFactors.every(f=>R.pow(p,(q-1)/f)!==1))break;
  }
  const {add,sub,neg,mul,pow}=R;
  const sq=x=>mul(x,x), inv=x=>pow(x,q-2);
  function roots(t){
    const A=sub(sq(t),1);
    if(p===2){
      if(!A)return [pow(t,q/2)];
      const h=mul(t,inv(sq(A)));
      const basis=[],basisInput=[];
      for(let i=0;i<k;i++){
        let u=1<<i, v=add(sq(u),u);
        for(let j=k-1;j>=0;j--)if(v&(1<<j)){
          if(basis[j]){v^=basis[j];u^=basisInput[j];}
          else{basis[j]=v;basisInput[j]=u;break;}
        }
      }
      let val=h,pre=0;
      for(let j=k-1;j>=0;j--)if(val&(1<<j)){
        if(!basis[j])return [];val^=basis[j];pre^=basisInput[j];
      }
      return [mul(A,pre),mul(A,add(pre,1))];
    }
    const D=sub(sq(A),mul(4%p,t)), half=(p+1)/2;
    if(!D)return [mul(half,A)];
    if(pow(D,(q-1)/2)!==1)return [];
    let m=0,d=q-1;while(d%2===0){m++;d/=2;}
    let v=pow(D,(d+1)/2), b=pow(D,d), c=pow(p,d);
    while(b!==1){
      let i=1,b2=sq(b);while(b2!==1){b2=sq(b2);i++;}
      if(i>=m)throw Error("invalid square root");
      let z=pow(c,2**(m-i-1));v=mul(v,z);c=sq(z);b=mul(b,c);m=i;
    }
    if(sq(v)!==D)throw Error("failed root certification");
    return [mul(half,add(A,v)),mul(half,sub(A,v))];
  }
  function extension(t,n){
    function product(x,y){
      const l=mul(x[0],y[0]), r=mul(x[1],y[1]);
      return [sub(l,mul(n,r)),add(add(mul(x[0],y[1]),mul(x[1],y[0])),mul(t,r))];
    }
    function xpower(e){let v=[1,0],u=[0,1];while(e){if(e%2)v=product(v,u);e=Math.floor(e/2);if(e)u=product(u,u);}return v;}
    const one=v=>v[0]===1&&v[1]===0;
    const primitive=()=>one(xpower(M))&&fs.every(f=>!one(xpower(M/f)));
    return {product,xpower,primitive};
  }
  function make(t,n,mode,phase){
    return {q,p,k,x_to_k:coeff,t,n,method:mode,...(phase==null?{}:{phase})};
  }
  // For large q the analytic quartic has many candidates; use pseudorandom
  // traces because the small ordinary integers all lie in the prime subfield.
  const tries=Math.min(10000,5*q);
  for(let i=0;i<tries;i++){
    const t=i<Math.min(q,64)?i:random(q);
    if(!t)continue;
    for(const n of roots(t)){
      if(!n)continue;
      const t2=sq(t), n2=sq(n);
      if(sub(sub(sub(mul(n,t2),n2),n),t)!==0)throw Error("wrong quartic solution");
      const G=add(sub(mul(t,t2),mul(5%p,mul(t,n))),add(n,n2));
      if(G && extension(t,n).primitive())return make(t,n,"quartic");
    }
  }
  if(q>255)throw Error("quartic search exhausted at "+q);
  for(let t=1;t<q;t++)for(let n=1;n<q;n++){
    const E=extension(t,n);
    if(!E.primitive())continue;
    let z=[1,0], run=0;
    for(let i=0;i<M+2*q+2;i++){
      run=z[1]===1?0:run+1;
      if(run===2*q+2)return make(t,n,"explicit-empty-arc",(i-run+1)%M);
      z=E.product(z,[0,1]);
    }
  }
  throw Error("no witness: "+q);
}
const certs=rows.map(([q,p,k])=>solve(q,p,k));
console.log(JSON.stringify(certs));
