import fs from 'node:fs';
import assert from 'node:assert/strict';
function verifySpecialized(row) {
  const m=row.m,D=1n<<BigInt(2*row.j),h=BigInt(m),q=1n<<h,mask=q-1n;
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
  return {m,j:row.j,exponent:String(d),output:String(y),inputs:xs.map(String)};
}
function fixedFoldCover(j,A){
 const D=4**j,zero=[0n,0n],one=[1n,0n],xx=[2n,0n];
 const plus=(a,b)=>[a[0]^b[0],a[1]^b[1]],sc=(x,a)=>x===0?zero:x===1?a:x===2?[a[1],a[0]^a[1]]:[a[0]^a[1],a[0]];
 function bin(a,b){if(a.toString(2).length<b.toString(2).length)[a,b]=[b,a];let r=0n,k=0n;while(b){if(b&1n)r^=a<<k;b>>=1n;k++}return r}
 function mul(a,b){const ac=bin(a[0],b[0]),bd=bin(a[1],b[1]);return [ac^bd,bin(a[0]^a[1],b[0]^b[1])^ac]}
 function sq(a){function spread(x){let s=0n,i=0n;while(x){if(x&1n)s|=1n<<i;x>>=1n;i+=2n}return s}const v=spread(a[1]);return [spread(a[0])^v,v]}
 const degree=a=>{let w=a[0]|a[1];return w===0n?-1:w.toString(2).length-1},lead=(a,d)=>Number((a[0]>>BigInt(d))&1n)+2*Number((a[1]>>BigInt(d))&1n);
 function div(a,b){let n=degree(b),l=lead(b,n),z=zero;let muls=[zero,b,sc(2,b),sc(3,b)];for(let d=degree(a); d>=n; d=degree(a)){let c=lead(a,d);if(l===2)c=[0,3,1,2][c];else if(l===3)c=[0,2,3,1][c];let v=muls[c],h=BigInt(d-n);a=[a[0]^(v[0]<<h),a[1]^(v[1]<<h)];z=[z[0]|(BigInt(c&1)<<h),z[1]|(BigInt(c>>1)<<h)]}return [z,a]}
 function gcd(a,b){while(degree(b)>=0){let r=div(a,b)[1];a=b;b=r}if(degree(a)<0)return zero;return sc([0,1,3,2][lead(a,degree(a))],a)}
 const lam=[(1n<<BigInt(D))^2n,0n],s=[6n,0n],V=[zero,plus(lam,one)],X=[zero,one];
 function km(a,b){const ac=mul(a[0],b[0]),bd=mul(a[1],b[1]);return [plus(ac,sc(2,bd)),plus(plus(mul(a[0],b[1]),mul(a[1],b[0])),mul(lam,bd))]}
 function kp(a,e){let z=[one,zero];while(e){if(e%2)z=km(z,a);a=km(a,a);e=Math.floor(e/2)}return z}
 const v=kp(V,D+1),t=km(km(kp([s,zero],2*D),km(X,X)),kp([s,V[1]],D+1)),p=plus(sc(A,v[0]),t[0]),q=plus(sc(A,v[1]),t[1]);
 let norm=plus(plus(sq(p),mul(lam,mul(p,q))),sc(2,sq(q)));let orig=norm,field=norm;
 let cs=[],g=x=>JSON.stringify(x.map(String));let z=xx;
 for(let i=1;degree(field)>0;i++){let a=div(sq(z),field)[1];z=div(sq(a),field)[1];let h=gcd(field,plus(z,xx));if(degree(h)<=0)continue;
 cs.push([i,degree(h)/i]);while(degree(h)>0){field=div(field,h)[0];h=gcd(field,h)}if(degree(field)>0)z=div(z,field)[1];if(i>degree(orig))throw Error('factor iteration')}
 return {j,D,A,norm_degree:degree(orig),norm_hex:orig.map(v=>'0x'+v.toString(16)),factor_degrees:cs}
}
const read=p=>JSON.parse(fs.readFileSync(new URL(p,import.meta.url),'utf8'));
const finite=read('finite-points.json'),physical=read('physical.json');assert.deepEqual(finite.map(verifySpecialized),physical);
for(const record of read('special-fibres.json'))assert.deepEqual(fixedFoldCover(record.j,record.A),record);
for(const j of [1,2])for(let m=6;m<=(j===1?42:58);m+=4)assert(finite.some(r=>r.j===j&&r.m===m));
console.log(finite.length,physical.reduce((s,r)=>s+r.inputs.length,0),'original derivative values, six specialization factorizations');
