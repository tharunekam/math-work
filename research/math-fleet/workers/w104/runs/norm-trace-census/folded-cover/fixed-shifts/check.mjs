import fs from 'node:fs';
import assert from 'node:assert/strict';
function foldedPencil(k,a,low,C){
 const B=2**a,D=2**k,map=Array.from({length:B},()=>new Uint16Array(B));
 for(let x=0;x<B;x++)for(let y=0;y<B;y++){let r=0,z=x,t=y;while(t){if(t&1)r^=z;t>>=1;z*=2;if(z>=B)z^=B+low}map[x][y]=r}
 for(let x=1;x<B;x++)if([...map[x]].filter(v=>v===1).length!==1)throw Error('field');
 const trim=v=>{while(v.length&&!v.at(-1))v.pop();return v},add=(x,y)=>trim(Array.from({length:Math.max(x.length,y.length)},(_,i)=>(x[i]||0)^(y[i]||0)));
 const sc=(x,c)=>trim(x.map(t=>map[c][t]));
 function mul(x,y){if(!x.length||!y.length)return [];let z=Array(x.length+y.length-1).fill(0);for(let i=0;i<x.length;i++)if(x[i]){let w=map[x[i]];for(let h=0;h<y.length;h++)if(y[h])z[h+i]^=w[y[h]]}return trim(z)}
 function sq(x){if(!x.length)return [];let z=Array(2*x.length-1).fill(0);for(let i=0;i<x.length;i++)z[2*i]=map[x[i]][x[i]];return z}
 const lam=Array(D+1).fill(0);lam[1]=lam[D]=1;const s=[0,1,1],X=[[],[1]],V=[[],add(lam,[1])];
 function pm(x,y){let bd=mul(x[1],y[1]);return [add(mul(x[0],y[0]),sc(bd,C)),add(add(mul(x[0],y[1]),mul(x[1],y[0])),mul(lam,bd))]}
 function ps(x){let d=sq(x[1]);return [add(sq(x[0]),sc(d,C)),mul(lam,d)]}
 function pp(x,e){let r=[[1],[]];while(e){if(e%2)r=pm(r,x);x=ps(x);e=Math.floor(e/2)}return r}
 const v=pp(V,D+1),t=pm(pm(pp([s,[]],2*D),ps(X)),pp([s,V[1]],D+1));
 const norm=(x)=>add(add(sq(x[0]),mul(lam,mul(x[0],x[1]))),sc(sq(x[1]),C));
 return [norm(t),mul(lam,add(mul(v[0],t[1]),mul(v[1],t[0]))),norm(v),...v,...t]
}
function pencilFactors(k,a,low,C,A){
 const B=2**a,mm=Array.from({length:B},()=>new Uint8Array(B));
 for(let x=0;x<B;x++)for(let y=0;y<B;y++){let r=0,z=x,t=y;while(t){if(t&1)r^=z;t>>=1;z*=2;if(z>=B)z^=B+low}mm[x][y]=r}
 let v=foldedPencil(k,a,low,C),K=Array.from({length:v[0].length},(_,i)=>(v[0][i]||0)^mm[A][v[1][i]||0]^mm[mm[A][A]][v[2][i]||0]);
 const trim=x=>{while(x.length&&!x.at(-1))x.pop();return x};
 function mon(x){if(!x.length||x.at(-1)===1)return x;let row=mm[mm[x.at(-1)].indexOf(1)];return x.map(c=>row[c])}
 function div(u,v){u=u.slice();let r=Array(Math.max(0,u.length-v.length+1)).fill(0),nz=[];for(let i=0;i+1<v.length;i++)if(v[i])nz.push(i);while(u.length>=v.length){let h=u.length-v.length,c=u.pop(),w=mm[c];r[h]=c;for(let i of nz)u[i+h]^=w[v[i]];trim(u)}return [r,u]}
 function gcd(u,v){while(v.length){v=mon(v);let r=div(u,v)[1];u=v;v=r}return mon(u)}
 function sq(x){let z=Array(Math.max(0,2*x.length-1)).fill(0);for(let i=0;i<x.length;i++)z[2*i]=mm[x[i]][x[i]];return z}
 let z=[0,1],fac=[];K=mon(trim(K));let n=K.length-1;
 for(let i=1;K.length>1;i++){for(let h=0;h<a;h++)z=div(sq(z),K)[1];let r=z.slice();while(r.length<2)r.push(0);r[1]^=1;let g=gcd(K,trim(r));if(g.length<2)continue;
 let count=(g.length-1)/i;if(!Number.isInteger(count))throw Error('incomplete degree');fac.push([i,count]);while(g.length>1){K=div(K,g)[0];g=gcd(K,g)}if(K.length>1)z=div(z,K)[1];
 if(i>n)throw Error('bad factorization')}
 return {k,a,low,C,A,n,factor_degrees:fac};
}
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
function primeFactors(n){let rest=n,fs=[];for(let t=2;t*t<=rest;t++){if(rest%t)continue;fs.push(t);while(!(rest%t))rest/=t}if(rest>1)fs.push(rest);return fs}
function primitive(g){const Q=2**g,M=Q-1,fs=primeFactors(M);for(let p=Q+1;p<2*Q;p+=2){function mul(x,y){let r=0;while(y){if(y&1)r^=x;y>>>=1;x*=2;if(x>=Q)x^=p}return r}function pow(k){let a=2,v=1;while(k){if(k&1)v=mul(v,a);a=mul(a,a);k>>>=1}return v}if(g===1)return 3;if(pow(M)===1&&fs.every(t=>pow(M/t)!==1))return p}throw Error('primitive')}

function fullSmall(m){const n=2*m,B=2**n,M=B-1,poly=primitive(n),exp=new Uint32Array(M),lg=new Uint32Array(B);let t=1;for(let i=0;i<M;i++){lg[t]=i;exp[i]=t;t*=2;if(t>=B)t^=poly}if(t!==1)throw Error('primitive');const q=2**m,rows=[];
 for(let k=1;k<=4;k++){const b=((q-1-(2**k))%(q-1)+q-1)%(q-1),d=b+(q-1)*((((1-b)*(q/2))%(q+1)+q+1)%(q+1));const counts=new Uint32Array(B),xs=[];let mx=0,y=0;
 const power=x=>x?exp[(lg[x]*d)%M]:0;for(let x=0;x<B;x+=2){let v=power(x)^power(x^1);counts[v]+=2;if(counts[v]>mx){mx=counts[v];y=v}}
 for(let x=0;x<B;x+=2)if((power(x)^power(x^1))===y)xs.push(x,x^1);rows.push({k,d,maximum:mx,output:y,inputs:xs})}return {m,n,poly,rows}}
const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),'utf8'));
for(const row of read('factorizations.json'))assert.deepEqual(pencilFactors(row.k,row.a,row.low,row.C,row.A),row);
const finite=read('finite-points.json'),physical=read('physical.json');assert.deepEqual(finite.map(verifySpecialized),physical);
for(const [k,cut] of [[1,35],[2,43],[3,53],[4,61]])for(let m=13;m<cut;m+=2)assert(finite.some(r=>r.m===m&&r.k===k));for(let m=12;m<=60;m+=8)assert(finite.some(r=>r.k===4&&r.m===m));
for(const row of read('small-spectra.json'))assert.deepEqual(fullSmall(row.m),row);
console.log(finite.length,physical.reduce((s,r)=>s+r.inputs.length,0),'physical values and exact small spectra');
