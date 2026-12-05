import fs from 'node:fs';
import assert from 'node:assert/strict';
function verifySpecialized(row) {
  const m=row.m,D=1n<<BigInt(row.k),h=BigInt(m),q=1n<<h,mask=q-1n;
  const modulus=BigInt(row.modulus),C=BigInt(row.C),A=BigInt(row.A);
  function bx(x,y){while(y){let r=x;while(r&&r.toString(2).length>=y.toString(2).length)r^=y<<BigInt(r.toString(2).length-y.toString(2).length);[x,y]=[y,r]}return x}
  function km(a,b){let r=0n;while(b){if(b&1n)r^=a;b>>=1n;a<<=1n;if(a&q)a^=modulus}return r}
  function lm(x,y){let a=x&mask,b=x>>h,c=y&mask,d=y>>h,ac=km(a,c),bd=km(b,d);return (ac^km(bd,C))|((km(a^b,c^d)^ac)<<h)}
  function pow(mult,x,n){let r=1n;while(n){if(n&1n)r=mult(r,x);x=mult(x,x);n>>=1n}return r}
  let frob=2n, trace=0n,z=C;for(let i=1;i<=m;i++){frob=km(frob,frob);if(i<=m/2&&bx(frob^2n,modulus)!==1n)throw Error('reducible');trace^=z;z=km(z,z)}
  if(frob!==2n||trace!==1n)throw Error('bad field model');
  const P=pow(km,pow(km,A,q-2n),q/2n),Y=P*q,y=pow(lm,Y,q*q/2n),b=((mask-D)%mask+mask)%mask,d=b+mask*((((1n-b)*(q/2n))%(q+1n)+q+1n)%(q+1n));
  const xs=[];for(let pair of row.parameters){let [X,t]=pair.map(BigInt),f=pow(km,t,D),s=km(t,t)^t,lam=t^f,V=km(1n^lam,X);
    if(!t||t===1n||!V||(km(X,X)^km(lam,X))!==C)throw Error('bad point');
    let J=1n^km(s,pow(km,V,q-2n)),v=km(pow(km,s,D),X);
    if(km(km(v,v),pow(km,J,D+1n))!==A)throw Error('bad fibre');
    let W=km(km(f,X),pow(km,t^1n,q-2n)),T=km(km(f^1n,X),pow(km,t,q-2n)),iv=pow(km,W^T,q-2n);
    let x=pow(lm,km(iv,T)|(iv<<h),q*q/2n);xs.push(x,x^1n);
  }
  if(xs.length<6||new Set(xs).size!==xs.length||xs.some(v=>(pow(lm,v,d)^pow(lm,v^1n,d))!==y))throw Error('physical derivative');
  return {m,k:row.k,exponent:String(d),output:String(y),inputs:xs.map(String)};
}
const read=p=>JSON.parse(fs.readFileSync(new URL(p,import.meta.url),'utf8'));
const orbits=read('orbit-seeds.json');assert.deepEqual(orbits.map(o=>verifySpecialized(o.r)),read('physical.json'));
for(const [a,p] of [[1,13],[1,17],[2,7],[2,11],[4,5]])for(let l=1;l<=(p-1)/2;l++)assert(orbits.some(o=>o.a===a&&o.p===p&&o.r.k===a*l&&o.r.m===a*p));
console.log(orbits.length,'fully verified shifted seed fibres');
