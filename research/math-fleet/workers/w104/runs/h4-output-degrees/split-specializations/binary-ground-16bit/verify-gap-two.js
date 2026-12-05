"use strict";
function primeDivisors(n){const out=[];for(let i=2;i<=n;++i){if(i*i>n){out.push(n);break;}if(n%i===0){out.push(i);do n/=i;while(n%i===0);}}return out;}
function integerGcd(a,b){return b===0?a:integerGcd(b,a%b);}
function powerInteger(a,n,mod){let r=1n,v=BigInt(a),e=BigInt(n),m=BigInt(mod);while(e>0n){if(e&1n)r=r*v%m;v=v*v%m;e>>=1n;}return Number(r);}
function high(n){return 31-Math.clz32(n);}
function rem(a,b){const db=high(b);while(a&&high(a)>=db)a^=b<<(high(a)-db);return a;}
function gcdPoly(a,b){while(b)[a,b]=[b,rem(a,b)];return a;}
function fieldArithmetic(f,m){
 const size=2**m,mask=size-1,red=new Uint32Array(size);
 for(let i=0;i<size;++i)red[i]=((i*2)&mask)^((i>>(m-1))?(f^size):0);
 function mul(a,b){let c=0;while(a){if(a&1)c^=b;b=red[b];a>>>=1;}return c;}
 function pow(a,d){let ans=1;for(let i=high(d);i>=0;--i){ans=mul(ans,ans);if(d&(1<<i))ans=mul(ans,a);}return ans;}
 let frob=2;const roots=new Map();
 for(let t=1;t<=m;++t){frob=mul(frob,frob);roots.set(t,frob);}
 if(frob!==2 || primeDivisors(m).some(p=>gcdPoly(roots.get(m/p)^2,f)!==1))throw Error("reducible field");
 return {size,pow};
}
const rows=require("./gap-two-witnesses.json");let checks=0;
for(const w of [...rows.seed_twenty_one,...rows.degree_thirteen]){
 const K=fieldArithmetic(w.modulus,w.degree);
 const points=w.representatives.flatMap(x=>[x,x^1]);
 if(new Set(points).size!==6)throw Error("pairs overlap");
 for(const x of points){
  if((K.pow(x,w.d)^K.pow(x^1,w.d))!==w.output||K.pow(x,w.d-1)===K.pow(x^1,w.d-1))throw Error("failed physical check");
  ++checks;
 }
}
console.log(JSON.stringify({individual_checks:checks}));
