import fs from 'node:fs';
import assert from 'node:assert/strict';
function rootsToFold(k,a,low,C0,m,binaryLow,A0,hex){
 const h=BigInt(m),q=1n<<h,mask=q-1n,mod=q|BigInt(binaryLow),D=1n<<BigInt(k);
 function mul(x,y){let s=0n;while(y){if(y&1n)s^=x;x<<=1n;if(x&q)x^=mod;y>>=1n}return s}
 function pow(x,e){let r=1n;while(e){if(e&1n)r=mul(r,x);x=mul(x,x);e>>=1n}return r}
 const inverse=x=>{if(!x)throw Error('zero inverse');return pow(x,q-2n)},sub=2**a;
 let beta=0n;for(let x=2n;!beta&&x<q;x++){let r=pow(x,mask/BigInt(sub-1)),z=r;for(let i=1;i<sub;i++){let e=0n;for(let j=a;j>=0;j--)e=mul(e,z)^BigInt(((sub|low)>>j)&1);if(!e){beta=z;break}z=mul(z,r)}}
 function decode(c){let e=0n;for(let i=a-1;i>=0;i--)e=mul(e,beta)^BigInt((c>>i)&1);return e}
 const C=decode(C0),A=decode(A0),trim=t=>{while(t.length&&!t.at(-1))t.pop();return t},add=(x,y)=>trim(Array.from({length:Math.max(x.length,y.length)},(_,i)=>(x[i]||0n)^(y[i]||0n)));
 function mon(t){if(t.length&&t.at(-1)!==1n){let iv=inverse(t.at(-1));return t.map(x=>mul(x,iv))}return t}
 function div(u,f){let r=u.slice(),quo=[];while(r.length>=f.length){let t=r.length-f.length,c=r.at(-1);quo[t]=c;for(let i=0;i<f.length;i++)r[t+i]^=mul(c,f[i]);trim(r)}return [Array.from({length:quo.length},(_,i)=>quo[i]||0n),r]}
 function gcd(u,v){while(v.length){v=mon(v);[u,v]=[v,div(u,v)[1]]}return mon(u)}
 function square(x,f){let r=Array(Math.max(0,2*x.length-1)).fill(0n);for(let i=0;i<x.length;i++)r[2*i]=mul(x[i],x[i]);return div(r,f)[1]}
 const H=mon(hex.match(/../g).map(z=>decode(parseInt(z,16)))),roots=[];
 function split(f){if(f.length<2)return;if(f.length===2){roots.push(f[0]);return}for(let i=0;i<m;i++){let z=[0n,1n<<BigInt(i)],tr=z;for(let h=1;h<m;h++){z=square(z,f);tr=add(tr,z)}let g=gcd(f,tr);if(g.length>1&&g.length<f.length){split(g);split(div(f,g)[0]);return}}throw Error('not all roots rational')}
 split(H);const basis=[];
 function red(x,v){while(x){let i=x.toString(2).length-1,b=basis[i];if(!b)break;x^=b[0];v^=b[1]}return [x,v]}
 for(let i=0;i<m;i++){let e=1n<<BigInt(i);let [x,v]=red(mul(e,e)^e,e);if(x)basis[x.toString(2).length-1]=[x,v]}
 const solve=x=>{let [r,v]=red(x,0n);return r?null:v};
 const pairs=[],seen=new Set();for(let s of roots){let t=solve(s);if(t===null||!s)continue;if(t&1n)t^=1n;let lam=t^pow(t,D);
 function qm(x,y){let bd=mul(x[1],y[1]);return [mul(x[0],y[0])^mul(C,bd),mul(x[0],y[1])^mul(x[1],y[0])^mul(lam,bd)]}
 function qp(x,n){let r=[1n,0n];while(n){if(n&1n)r=qm(r,x);x=qm(x,x);n>>=1n}return r}
 const X=[0n,1n],v=qp([0n,1n^lam],D+1n),b=qm(qm([pow(s,2n*D),0n],qm(X,X)),qp([s,1n^lam],D+1n)),c0=mul(A,v[0])^b[0],c1=mul(A,v[1])^b[1],xs=[];
 if(c1)xs.push(mul(c0,inverse(c1)));else if(!c0){if(!lam)xs.push(pow(C,q/2n));else{let v=solve(mul(C,inverse(mul(lam,lam))));if(v!==null)xs.push(mul(lam,v),mul(lam,v^1n))}}
 for(let x of xs){let V=mul(1n^lam,x);if(!V)continue;let J=1n^mul(s,inverse(V)),u=mul(pow(s,D),x);if((mul(x,x)^mul(lam,x))!==C||mul(mul(u,u),pow(J,D+1n))!==A)continue;
 let key=[x,t].join('/');if(!seen.has(key)){seen.add(key);pairs.push([String(x),String(t)])}}
 }
 return {m,k,modulus:String(mod),C:String(C),A:String(A),coefficient_degree:a,coefficient_modulus:sub|low,coefficient_generator:String(beta),base_target:A0,linear_s:roots.length,parameters:pairs}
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
function verifyOdd(p){let n=p.dimension,m=n/2,mod=BigInt(p.modulus_hex),M=(1n<<BigInt(n))-1n,q=1n<<BigInt(m);function mul(a,b){let r=0n;while(b){if(b&1n)r^=a;a<<=1n;if(a>M)a^=mod;b>>=1n}return r}function pow(a,e){let r=1n;while(e){if(e&1n)r=mul(r,a);a=mul(a,a);e>>=1n}return r}function deg(a){return a.toString(2).length-1}function gcd(a,b){while(b){while(a&&deg(a)>=deg(b))a^=b<<BigInt(deg(a)-deg(b));[a,b]=[b,a]}return a}let x=2n;for(let k=1;k<=n;k++){x=mul(x,x);if(k<=m&&gcd(x^2n,mod)!==1n)throw Error('reducible')}if(x!==2n||deg(mod)!==n)throw Error('dimension');if(BigInt(p.rows[0].exponent)*BigInt(p.rows[1].exponent)%M!==1n)throw Error('inverse');let d=BigInt(p.rows[0].exponent);if(d%(q-1n)!==BigInt(p.expected_base))throw Error('base');for(let r of p.rows){let e=BigInt(r.exponent),y=BigInt(r.output_hex),xs=new Set(r.inputs_hex.map(BigInt));if(xs.size!==p.fibre_size||xs.size!==r.inputs_hex.length||e%(q+1n)!==1n||![...xs].every(v=>xs.has(v^1n)&&(pow(v,e)^pow(v^1n,e))===y))throw Error('original')}return p.rows.length*p.fibre_size}

const get=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),'utf8'));
const r=rootsToFold(8,4,3,8,44,33,6,'090f0f0707070b0c00090401');assert.deepEqual(r,get('degree88-k8.json'));assert.deepEqual(verifySpecialized(r),get('degree88-k8-physical.json'));assert.equal(verifyOdd(get('degree88-k8-binary.json')),44);console.log('22 original inputs at each of two inverse exponents');
