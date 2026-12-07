// Uses the pinned W50 cyclotomic integer library, previously used for the full-norm search.
// Pass the W50 research run directory, conductor, first star index, exclusive final index.
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
const p=path.resolve(process.argv[2],'certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs');
const bytes=fs.readFileSync(p);
if(createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex')!=='1c9fdbd6c7e2dc4fc325cda3a67630848d242b5d')throw Error('Incorrect cyclotomic integer library');
const {cyclotomic}=await import(pathToFileURL(p).href);
const M=Number(process.argv[3]||150),start=Number(process.argv[4]||0),end=Number(process.argv[5]||Number.MAX_SAFE_INTEGER);
let relativeDegree=M/30;
if(!Number.isSafeInteger(relativeDegree)||relativeDegree<1)throw Error('Invalid conductor');
while(relativeDegree%5===0)relativeDegree/=5;
if(relativeDegree!==1)throw Error('Require 30 times a power of five');
const gcd = (a,b) => b ? gcd(b,a%b) : a;
const mod = (a,n) => (a%n+n)%n;
const S=10n**30n, Z=1000000000;
function atanInv(v) {
  const a=BigInt(v); let P=a,sum=0n;
  for(let k=0;k<50;k++) {sum+=BigInt(1-2*(k%2))*S/(BigInt(2*k+1)*P); P*=a*a}
  return sum;
}
const pi=16n*atanInv(5)-4n*atanInv(239);
const cosCache=new Map();
function cosine(a,n) {
  a=mod(a,n);a=Math.min(a,n-a);
  const g=gcd(n,a);a/=g;n/=g; const key=a+'/'+n;
  if(cosCache.has(key))return cosCache.get(key);
  const X=2n*BigInt(a)*pi/BigInt(n);let term=S,total=S;
  for(let k=1;k<=32;k++){term=term*X*X/(S*S*BigInt(2*k*(2*k-1)));total+=k%2?-term:term}
  const val=Number(total*BigInt(Z)/S);cosCache.set(key,val);return val;
}
function sparseDyadic(m,cyclotomic){
 const s=m/30,d=8*s,Q=cyclotomic(30);
 if(!Number.isInteger(s))throw Error("bad conductor");
 const mod=(a,n)=>(a%n+n)%n, z30=Array.from({length:30},(_,i)=>Q.z(i).v.map(Number)),zero=Array(d).fill(0);
 const phases=Array.from({length:m},(_,i)=>{const v=zero.slice(),r=i%s;for(let k=0;k<8;k++)v[r+k*s]=z30[Math.floor(i/s)][k];return v;});
 const root=i=>phases[mod(i,m)], key=a=>a.join(','), add=(a,b)=>a.map((x,i)=>x+b[i]), sub=(a,b)=>a.map((x,i)=>x-b[i]), neg=a=>a.map(x=>-x);
 const eq=(a,b)=>a.every((x,i)=>x===b[i]);
 function put(w,j,n){const idx=mod(j,m),z=phases[idx];for(let k=idx%s;k<d;k+=s)w[k]+=n*z[k];}
 function shift(v,j,sign=1){const w=zero.slice();for(let i=0;i<d;i++)if(v[i])put(w,j+i*sign,v[i]);return w;}
 function mul(a,b){const w=zero.slice();for(let i=0;i<d;i++)if(a[i])for(let j=0;j<d;j++)if(b[j])put(w,i+j,a[i]*b[j]);return w;}
 const conj=v=>shift(v,0,-1);
 const cache=new Map(), one=phases[0];
 const block=(v,i)=>Q.rat(Array.from({length:8},(_,k)=>BigInt(v[i+k*s])));
 const support=(v)=>Array.from({length:s},(_,j)=>j).filter(j=>{for(let k=j;k<d;k+=s)if(v[k])return true;return false});
 function belongs(w){const id=key(w);if(cache.has(id))return cache.get(id);
   const v=conj(w),a=support(w),b=support(v),r=a[0];if(r===undefined)throw Error("zero");
   for(const j of b){const e=mod(r-j,s);
     if(!b.every(x=>a.includes(mod(x+e,s))))continue;
     const u=shift(v,e),A=block(w,r),B=block(u,r);
     if(!a.every(x=>x===r||Q.eq(Q.mul(block(w,x),B),Q.mul(block(u,x),A))))continue;
     const c=Q.div(A,B);
     if((c.d&(c.d-1n))===0n){cache.set(id,true);return true;}
   }
   cache.set(id,false);return false;
 }
 function long(w){
   const v=sub(mul(w,conj(w)),one);if(eq(v,zero))return false;
   let sum=0n,err=0n;for(let j=0;j<d;j++)if(v[j]){
     if(!Number.isSafeInteger(v[j]))throw Error("unsafe coefficient");
     const c=BigInt(v[j]);sum+=c*BigInt(cosine(j,m));err+=2n*(c<0n?-c:c);
   }
   if(sum>err)return true;if(sum< -err)return false;throw Error("uncertified sign");
 }
 return {d,s,zero,one,root,phases,add,sub,neg,mul,eq,key,shift,conj,belongs,long};
}
function modularNormTester(m,K){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 let p=0;
 for(let j=1;j<=5000;j++){const q=1+j*m;if(q<40000)continue;let ok=true;for(let t=2;t*t<=q;t++)if(q%t===0){ok=false;break;}if(ok){p=q;break;}}
 if(!p||p>1000000)throw Error('split-prime precondition');
 function pow(a,n){let b=1;for(;n;n=Math.floor(n/2),a=a*a%p)if(n%2)b=b*a%p;return b;}
 let z;
 for(let a=2;a<p;a++){const y=pow(a,(p-1)/m);if([2,3,5].every(t=>pow(y,m/t)!==1)){z=y;break;}}
 if(!z)throw Error('primitive image missing');
 const U=Array.from({length:m},(_,i)=>i).filter(i=>gcd(i,m)===1),roots=Array.from({length:m},(_,i)=>pow(z,i));
 return function norm(w){const support=w.map((v,i)=>v?i:-1).filter(i=>i>=0);
  let n=1;for(const h of U){let v=0;for(const j of support)v+=w[j]*roots[j*h%m];if(!Number.isSafeInteger(v))throw Error('unsafe modular evaluation');n=(n*((v%p+p)%p))%p;}return n;};
}
function sparseCore(M,cyclotomic,limit,first=0,last=M) {
 const K=sparseDyadic(M,cyclotomic),z=K.root,zero=K.zero,one=K.one;
 const slot=new Map(K.phases.map((x,i)=>[K.key(x),i])),memo=new Map(),norm=modularNormTester(M,K);
   function gcd(a, b) {
    while (b) {
      [a, b] = [b, a % b]
    }
    return a
  }

  function primePower(h) {
    for (let p = 2; p <= h; p++) {
      if (h % p === 0) {
        while (h % p === 0) h /= p;
        return h === 1
      }
    }
    return false
  }

  function near(d) {
    const u = (d % M + M) % M,
      f = Math.min(u, M - u);
    return f > 0 && 6 * f <= M && !primePower(M / gcd(f, M))
  }

 function datum(w){
  let id=K.key(w);if(slot.has(id))return "";
  if(memo.has(id))return memo.get(id);
  let r=w;if(K.belongs(w))r=K.long(w)||norm(w)!==1?"forbidden":"";
  memo.set(id,r);memo.set(K.key(K.neg(w)),r);return r;
 }
 function compatible(points){
  let angle=null;
  for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){
   const info=datum(K.sub(points[i],points[j]));if(info==="forbidden")return false;
   if(info){if(angle&&!K.belongs(K.mul(angle,K.conj(info))))return false;angle=info;}
  }return true;
 }
   const cases = [],
    seenStar = new Set();

  function inspect(S) {
    const reflected = S.map(i => S.at(-1) - i).reverse();
    const key = [S.join(','), reflected.join(',')].sort()[0];
    if (seenStar.has(key)) return;
    seenStar.add(key);
    if (seenStar.size-1<first||seenStar.size-1>=last)return;
    let nodes = 0,
      maximum = 0,
      closed = 0,
      open = 0;
    const sample = [];
    const revisit = new Set();

    function grow(A) {
      const key = A.map(K.key).sort().join('|');
      if (revisit.has(key)) return;
      revisit.add(key);
      nodes++;
      maximum = Math.max(maximum, A.length);
      let choices = null;
      for (let j = 0; j < A.length; j++) {
        const moves = [];
        for (let k = 0; k < A.length; k++)
          if (j !== k) {
            const delta = K.sub(A[k], A[j]);
            const angle = slot.get(K.key(delta));
            if (angle !== undefined) moves.push(angle)
          }
        if (moves.length >= 2) continue;
        if (moves.length !== 1) throw Error('isolated');
        const next = [];
        for (let i = 0; i < M; i++)
          if (near(i - moves[0])) {
            const z0 = K.add(A[j], z(i));
            if (!A.some(x => K.eq(x, z0)) && compatible([...A, z0])) next.push(z0)
          }
        if (!next.length) return;
        if (choices === null || next.length < choices.length) choices = next;
      }
      if (choices === null) {
        closed++;
        if (sample.length < 2) sample.push({
          closed: true,
          sites: A.map(w => w.map(Number))
        });
        return
      }
      if (A.length >= limit) {
        open++;
        if (sample.length < 2) sample.push({
          open: true,
          sites: A.map(w => w.map(Number))
        });
        return
      }
      for (const w of choices) grow([...A, w]);
    }
    grow([zero, ...S.map(z)]);
    cases.push({
      S,
      nodes,
      maximum,
      closed,
      open,
      sample
    });
  }
  for (let i = 1; 6 * i < M; i++)
    for (let j = i + 1; 6 * j <= M; j++)
      if (near(i) && near(j) && near(j - i)) inspect([0, i, j]);
  return {
    M,
    limit,
    cases,
    allStars:seenStar.size,nodes: cases.reduce((n, x) => n + x.nodes, 0),
    unresolved: cases.filter(x => x.closed || x.open).map(x => [x.S, x.closed, x.open])
  };
}


console.log(JSON.stringify(sparseCore(M,cyclotomic,11,start,end),null,2));
