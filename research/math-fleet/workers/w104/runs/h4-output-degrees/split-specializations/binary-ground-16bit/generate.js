"use strict";
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
const orderCache=new Map();
function modPow(a,n,d){let v=1;while(n){if(n%2)v=v*a%d;a=a*a%d;n=Math.floor(n/2);}return v;}
function ord2(d){if(orderCache.has(d))return orderCache.get(d);let t=d;for(const p of factors(d))t=t/p*(p-1);for(const p of factors(t))while(t%p===0 && modPow(2,t/p,d)===1)t/=p;orderCache.set(d,t);return t;}
function mulRaw(a,b,mod,q){let x=0;while(b){if(b%2)x^=a;b>>>=1;a<<=1;if(a>=q)a^=mod;}return x;}
function powRaw(a,n,mod,q){let x=1;while(n){if(n%2)x=mulRaw(x,a,mod,q);a=mulRaw(a,a,mod,q);n=Math.floor(n/2);}return x;}
function factors(n){const out=[];for(let p=2;p*p<=n;++p){if(n%p)continue;out.push(p);while(n%p===0)n/=p;}if(n>1)out.push(n);return out;}
function field(m){
 const q=2**m, ord=q-1, fac=factors(ord);let mod=q+1;
 for(;mod<2*q;mod+=2){if(powRaw(2,ord,mod,q)!==1||fac.some(p=>powRaw(2,ord/p,mod,q)===1))continue;break;}
 if(mod>=2*q)throw Error("no primitive modulus for degree "+m);
 const e=new Uint32Array(2*ord),log=new Int32Array(q);let x=1;for(let i=0;i<ord;++i){e[i]=e[i+ord]=x;log[x]=i;x<<=1;if(x>=q)x^=mod;}
 function pow(a,n){return a?e[(log[a]*(n%ord+ord))%ord]:0;}
 return {q,mod,pow,ex:e,logs:log};
}
function simpleGround(d,K){
 const out=new Map(),r=(d-1)/((d-1)&-(d-1));
 for(let x=0;x<K.q;x+=2){
  if(K.pow(x,r)===K.pow(x+1,r))continue;
  const y=K.pow(x,d)^K.pow(x+1,d),xs=out.get(y);
  if(!xs)out.set(y,[x]);else {xs.push(x);if(xs.length===3)return {d,modulus:K.mod,representatives:xs,output:y};}
 }
 return null;
}
function run(maxD,primes,condition){
 const exc=new Set();for(let v=2;v<=maxD;v*=2){exc.add(v+1);exc.add(v*v-v+1);}
 let pending=[];for(let d=3;d<=maxD;d+=2)if(!exc.has(d))pending.push(d);
 const rows=[],summary={};
 for(let p of primes){let n=0;const K=field(p);const keep=[];for(let d of pending){
  if(condition==="ord" && gcd(ord2(d),p)!==1){keep.push(d);continue;}
  const w=simpleGround(d,K);if(w){rows.push({...w,degree:p,order:ord2(d)});++n;}else keep.push(d);
 }pending=keep;summary[p]=n;if(!pending.length)break;}
 return {maximum:maxD,condition,rows,pending,summary};
}
if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]||255),[3,5,7,9,11,13,15,17,19,21,23],process.argv[3]||"ord")));
