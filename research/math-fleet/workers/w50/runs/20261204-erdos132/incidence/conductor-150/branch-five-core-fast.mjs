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
 const s=m/30,Q=cyclotomic(30),mod=(a,n)=>(a%n+n)%n;
 const z30=Array.from({length:30},(_,i)=>Q.z(i).v.map(Number));
 const zero=[],key=v=>v.join(','),eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 function emit(v){const result=[];for(const i of [...v.keys()].sort((a,b)=>a-b)){const n=v.get(i);if(n){if(!Number.isSafeInteger(n))throw Error('unsafe coefficient');result.push(i,n);}}return result;}
 function addTerm(acc,i,n){acc.set(i,(acc.get(i)||0)+n);}
 function put(acc,i,n){i=mod(i,m);const r=i%s,block=z30[Math.floor(i/s)];for(let k=0;k<8;k++)if(block[k])addTerm(acc,r+s*k,n*block[k]);}
 const phases=Array.from({length:m},(_,i)=>{const a=new Map();put(a,i,1);return emit(a);});
 const root=i=>phases[mod(i,m)],one=root(0);
 function combine(a,b,sign){const c=new Map();for(let j=0;j<a.length;j+=2)c.set(a[j],a[j+1]);for(let j=0;j<b.length;j+=2)addTerm(c,b[j],sign*b[j+1]);return emit(c);}
 const add=(a,b)=>combine(a,b,1),sub=(a,b)=>combine(a,b,-1),neg=a=>a.map((x,i)=>i%2?-x:x);
 function shift(a,j,sign=1){const c=new Map();for(let i=0;i<a.length;i+=2)put(c,j+sign*a[i],a[i+1]);return emit(c);}
 function mul(a,b){const c=new Map();for(let i=0;i<a.length;i+=2)for(let j=0;j<b.length;j+=2)put(c,a[i]+b[j],a[i+1]*b[j+1]);return emit(c);}
 const conj=v=>shift(v,0,-1),cache=new Map();
 const support=v=>new Set(v.filter((x,i)=>i%2===0).map(i=>i%s));
 const qRoot=z30.map(a=>a.join(',')),dCache=new Map(),qProduct=new Map();
 function blocks(v){const out=new Map();for(let i=0;i<v.length;i+=2){const exp=v[i],r=exp%s;if(!out.has(r))out.set(r,Array(8).fill(0));out.get(r)[Math.floor(exp/s)]=v[i+1];}return out;}
 function qMul(a,b){const ak=a.join(','),bk=b.join(','),key=ak<bk?ak+'|'+bk:bk+'|'+ak;
  if(qProduct.has(key))return qProduct.get(key);
  const r=Array(8).fill(0);for(let i=0;i<8;i++)if(a[i])for(let j=0;j<8;j++)if(b[j])for(let k=0;k<8;k++)r[k]+=a[i]*b[j]*z30[i+j][k];
  if(!r.every(Number.isSafeInteger))throw Error('unsafe relative coefficient');const result=r.join(',');qProduct.set(key,result);return result;}
 function qDyadic(a,b){const ak=a.join(','),bk=b.join(',');if(ak===bk||qRoot.includes(ak)&&qRoot.includes(bk))return true;
  const key=ak+'|'+bk;if(dCache.has(key))return dCache.get(key);
  const c=Q.div(Q.rat(a.map(BigInt)),Q.rat(b.map(BigInt))),v=(c.d&(c.d-1n))===0n;dCache.set(key,v);return v;}
 function belongs(w){const id=key(w);if(cache.has(id))return cache.get(id);
   const v=conj(w),a=support(w),b=support(v),r=a.values().next().value;
   if(r===undefined)throw Error('zero');
   let ws;
   for(const j of b){const e=mod(r-j,s);if(![...b].every(x=>a.has(mod(x+e,s))))continue;
     ws??=blocks(w);const u=blocks(shift(v,e)),A=ws.get(r),B=u.get(r);
     if(![...a].every(x=>x===r||qMul(ws.get(x),B)===qMul(u.get(x),A)))continue;
     if(qDyadic(A,B)){cache.set(id,true);return true;}
   }
   cache.set(id,false);return false;
 }
 function long(w){const v=sub(mul(w,conj(w)),one);if(!v.length)return false;let sum=0n,err=0n;for(let j=0;j<v.length;j+=2){const c=BigInt(v[j+1]);sum+=c*BigInt(cosine(v[j],m));err+=2n*(c<0n?-c:c);}if(sum>err)return true;if(sum< -err)return false;throw Error('uncertified sign');}
 return {d:8*s,s,zero,one,root,phases,add,sub,neg,mul,eq,key,shift,conj,belongs,long};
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
 return function norm(w){let n=1;for(const h of U){let v=0;for(let i=0;i<w.length;i+=2)v+=w[i+1]*roots[w[i]*h%m];if(!Number.isSafeInteger(v))throw Error('unsafe modular evaluation');n=(n*((v%p+p)%p))%p;}return n;};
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

  function checkNear(d) {
    const u = (d % M + M) % M,
      f = Math.min(u, M - u);
    return f > 0 && 6 * f <= M && !primePower(M / gcd(f, M))
  }

 const nearTable=Array.from({length:M},(_,i)=>checkNear(i));
 function near(d){return nearTable[mod(d,M)];}
 function datum(w){
  let id=K.key(w);if(slot.has(id))return "";
  if(memo.has(id))return memo.get(id);
  let r=w;if(K.belongs(w))r=K.long(w)||norm(w)!==1?"forbidden":"";
  memo.set(id,r);memo.set(K.key(K.neg(w)),r);return r;
 }
 function extension(points,z,known){let angle=known;
  for(const y of points){const info=datum(K.sub(z,y));if(info==="forbidden")return false;
   if(info){if(angle&&!K.belongs(K.mul(angle,K.conj(info))))return false;angle=info;}
  }
  return angle;
 }
   const cases = [],
    seenStar = new Set();

  function inspect(S) {
    const reflected = S.map(i => S.at(-1) - i).reverse();
    const key = [S.join(','), reflected.join(',')].sort()[0];
    if (seenStar.has(key)) return;
    seenStar.add(key);
    if (seenStar.size-1<first||seenStar.size-1>=last)return;
    const eligible=S.map((r,k)=>{
      const [a,c]=S.filter((_,i)=>i!==k).map(x=>mod(x-r,K.s));
      const allowed=new Set();
      function symmetric(t,a){return t===0||a===0||t===a||mod(t+a,K.s)===0||mod(2*t-a,K.s)===0||mod(t-2*a,K.s)===0;}
      for(let t=0;t<K.s;t++){
        const levels=[0,t,-t,a,-c,t-c,a-t,a-c].map(v=>mod(v,K.s));
        if(symmetric(t,a)||symmetric(t,c)||new Set(levels).size<8)allowed.add(t);
      }
      return allowed;
    });
    let nodes = 0,
      maximum = 0,
      closed = 0,
      open = 0;
    const sample = [];
    const revisit = new Set();

    function grow(A,known) {
      const key = A.map(K.key).sort().join('|');
      if (revisit.has(key)) return;
      revisit.add(key);
      nodes++;
      maximum = Math.max(maximum, A.length);
      let choices = null;
      const order = A.length===4 ? [2,1,3,0] : Array.from({length:A.length},(_,i)=>i);
      for (const j of order) {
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
            if (j>0 && j<=3 && !eligible[j-1].has(mod(i-S[j-1],K.s))) continue;
            const z0 = K.add(A[j], z(i));
            if (!A.some(x => K.eq(x, z0))) {const relation=extension(A,z0,known);if(relation!==false)next.push([z0,relation]);}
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
      for (const [w,relation] of choices) grow([...A, w],relation);
    }
    grow([zero, ...S.map(z)],null);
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
