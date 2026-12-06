import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {balancedOrbits,congruenceLines} from '../projective-grids/balanced-pell-orbits.mjs';
import {firstSieve} from '../projective-grids/single-orbit-exponent-sieve.mjs';
const Z=BigInt;

function gcd64(a,b){while(b)[a,b]=[b,a%b];return a;}
function pow64(a,n,p){let z=1n;while(n){if(n%2n)z=z*a%p;a=a*a%p;n>>=1n;}return z;}
const primeCache64=new Set([2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]),fCache64=new Map;
function factor64(k){
  if(fCache64.has(k))return fCache64.get(k);
  if(k===1n)return [];
  const small=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n];
  function probable(n){
    if(n<2n)return false;
    for(const p of small)if(n%p===0n)return n===p;
    let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++;}
    for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
      if(a%n===0n)continue;let x=pow64(a%n,d,n);if(x===1n||x===n-1n)continue;
      let ok=false;for(let i=1;i<s;i++){x=x*x%n;if(x===n-1n){ok=true;break;}}if(!ok)return false;
    }
    return true;
  }
  function divisor(n){
    for(const p of small)if(n%p===0n)return p;
    for(let c=1n;c<4096n;c++){
      let x=2n,y=2n;for(let j=0;j<250000;j++){
        x=(x*x+c)%n;y=(y*y+c)%n;y=(y*y+c)%n;const h=gcd64(x>y?x-y:y-x,n);
        if(h===n)break;if(h>1n)return h;
      }
    }
    throw Error('Factor search limit '+n);
  }
  function split(n){
    if(n===1n)return [];
    if(primeCache64.has(n))return [n];
    if(probable(n)){
      const sub=factor64(n-1n);
      if(sub.reduce((x,[p,e])=>x*p**BigInt(e),1n)!==n-1n)throw Error('Incomplete primality factorization');
      for(const [q]of sub){let ok=false;for(let a=2n;a<10000n&&a<n;a++)if(pow64(a,n-1n,n)===1n&&gcd64(n+pow64(a,(n-1n)/q,n)-1n,n)===1n){ok=true;break;}if(!ok)throw Error('Unproved prime '+n);}
      primeCache64.add(n);return [n];
    }
    const d=divisor(n);return split(d).concat(split(n/d));
  }
  const raw=split(k).sort((a,b)=>a<b?-1:a>b?1:0),out=[];
  for(const v of raw){if(out.at(-1)?.[0]===v)out.at(-1)[1]++;else out.push([v,1]);}
  if(out.reduce((x,[p,e])=>x*p**BigInt(e),1n)!==k)throw Error('Factor product');fCache64.set(k,out);return out;
}
function compactSupports64(abc,extraModuli=[]){let dif=[[0,1],[0,2],[1,2]],factors=dif.map(([i,j])=>factor64(abc[j]-abc[i]).map(q=>q[0])),primes=[...new Set(factors.flat())].sort((a,b)=>a<b?-1:a>b?1:0);if(primes.length>23)throw Error('dimension');let masks=abc.map((a,i)=>{let ps=new Set(dif.flatMap(([j,k],p)=>i===j||i===k?factors[p]:[])),out=[0];primes.forEach((p,j)=>{if(ps.has(p)&&a%p!==0n)out=out.concat(out.map(s=>s+(1<<j)))});return out});let w=new Set(masks[2]),ds=new Map([[0,1n]]);function d(mask){if(!ds.has(mask)){let low=mask&-mask;ds.set(mask,d(mask^low)*Z(primes[31-Math.clz32(low)]))}return ds.get(mask)}function pow(a,b,p){let r=1n;for(;b;b>>=1n,a=a*a%p)if(b&1n)r=r*a%p;return r}
let leg=masks.map((M,i)=>{let qs=factor64(abc[i]).map(y=>Z(y[0])).filter(p=>p>2n);return M.filter(m=>qs.every(p=>pow(d(m)%p,(p-1n)/2n,p)===1n))});w=new Set(leg[2]);let arr=[];for(let u of leg[0])for(let v of leg[1])if(w.has(u^v))arr.push([u,v,u^v]);let initial=arr.length;
for(let M of [64,81,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,125,169,289,529,2809,...extraModuli]){const sq=Array.from(new Set(Array.from({length:M},(_,i)=>i*i%M))),W=Math.ceil(M/32),maps=abc.map(()=>new Map),lookup=abc.map(()=>new Map);function table(i,mask){if(maps[i].has(mask))return maps[i].get(mask);let f=Number(d(mask)%Z(M)),V;if(lookup[i].has(f))V=lookup[i].get(f);else{let v=new Uint8Array(M);for(let x of sq)v[f*x%M]=1;V=new Uint32Array(W);let a=Number(abc[i]%BigInt(M));for(let x=0;x<M;x++)if(v[(1+a*x)%M])V[x>>5]|=1<<(x%32);lookup[i].set(f,V)}maps[i].set(mask,V);return V}arr=arr.filter(([a,b,c])=>{let A=table(0,a),B=table(1,b),C=table(2,c);for(let j=0;j<W;j++)if(A[j]&B[j]&C[j])return true;return false})}
return {primes,initial,rows:arr.map(v=>v.map(m=>String(d(m))))}}

function fields64(abc,extra){
 const sf=n=>factor64(n).reduce((v,[p,e])=>e%2?v*p:v,1n);
 const combine=(u,v)=>u*v/gcd64(u,v)**2n,ks=abc.map(sf),z=compactSupports64(abc,extra);
 return z.rows.map(ds=>({X:abc.map(String),ds,D:[[0,1],[0,2],[1,2]].map(([i,j])=>String(combine(combine(ks[i],ks[j]),BigInt(ds[3-i-j]))))}));
}

function locallyRamified(abc,ds,p){
 const mod=x=>(x%p+p)%p,rootTest=x=>!mod(x)||pow64(mod(x),(p-1n)/2n,p)===1n;
 const forced=ds.flatMap((d,i)=>d%p===0n?[i]:[]);if(!forced.length)return true;
 if(forced.some(i=>abc[i]%p===0n))return false;
 const inv=x=>pow64(mod(x),p-2n,p),x0=mod(-inv(abc[forced[0]]));
 if(forced.some(i=>mod(1n+abc[i]*x0)))return false;
 let T=null;const active=[];
 for(const [i,a]of abc.entries()){
   const val=1n+a*x0,d=ds[i];
   if(val%p){if(d%p===0n||!rootTest(val*inv(d)))return false;continue;}
   const w=val/p;
   if(d%p){const t=mod(-w*inv(a));if(T!==null&&T!==t)return false;T=t;}
   else active.push([w,a,inv(d/p)]);
 }
 if(T!==null)return active.every(([w,a,u])=>rootTest((w+a*T)*u));
 if(active.length>2)throw Error('Unexpected square-class parity');
 return true;
}

function boundedEvents(D,k,lines,coefPair,decimalExponent){
  const root=n=>{let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(x+n/x)>>1n;if(z>=x)return x;x=z;}};
  const S=root(D),den=2n*coefPair[0]*coefPair[1],bits=4*decimalExponent+den.toString(2).length+2,stop=bits*2+4;
  const outs=[];
  for(const [l,[m0,z0]]of lines.entries()){
    const g=k/root(m0);if(g*g*m0!==k*k)throw Error('Wrong congruence line');
    if(z0>S||m0>2n*S)throw Error('Unreduced initial line');
    const a0=(S-z0)/m0,p0=a0*m0+z0,q0=(D-p0*p0)/m0;
    const events=[];
    if(S<2n**49n){
      const sn=Number(S);let p=Number(p0),q=Number(q0),prev=Number(m0),sig=-1;
      for(let n=1;n<=stop;n++){if(q===sig)events.push(n);const a=Math.floor((sn+p)/q),p1=a*q-p,q1=prev+a*(p-p1);prev=q;q=q1;p=p1;sig=-sig;}
    }else{
      let p=p0,q=q0,prev=m0,sig=-1n;
      for(let n=1;n<=stop;n++){if(q===sig)events.push(n);const a=(S+p)/q,p1=a*q-p,q1=prev+a*(p-p1);prev=q;q=q1;p=p1;sig=-sig;}
    }
    outs.push({line:l,events});
  }
  return {decimalExponent,stop,lines:outs};
}
const receipt=JSON.parse(readFileSync(new URL('./even-fibonacci-million-digits.json',import.meta.url),'utf8'));
const abc=receipt.abc.map(BigInt), [a,b,c]=abc, k=b-a;
for(const [n,expected]of receipt.factors){
  assert.deepEqual(factor64(BigInt(n)).map(([p,e])=>[String(p),e]),expected);
}
const all=fields64(abc);
const ramified=[...new Set([b-a,c-a,c-b].flatMap(v=>factor64(v).map(([p])=>p)))].filter(p=>p>2n);
assert.equal(all.length,receipt.initial);
const rows=all.filter(r=>ramified.every(p=>locallyRamified(abc,r.ds.map(BigInt),p)));
assert.equal(rows.length,receipt.classes.length);
const result=new Set;
for(const [i,row]of rows.entries()){
  const record=receipt.classes[i];
  assert.deepEqual(row.ds,record.ds);assert.deepEqual(row.D,record.D);
  if(record.method==='split'){
    assert.equal(row.D[0],'1');
    for(let u=1n;u<=k;u++)if(k*k%u===0n){
      const v=k*k/u;if((u+v)%2n)continue;
      const z=(u+v)/2n-a-b;if(z>0n&&z%(2n*a*b)===0n)result.add(String(z/(2n*a*b)));
    }
  }else if(record.method==='bounded'){
    const D=BigInt(row.D[0]),z=boundedEvents(D,k,congruenceLines(D,k),[a,b],1000000);
    assert.deepEqual(z,receipt.bounded[i]);assert(z.lines.every(l=>l.events.length===0));
  }else{
    row.per=[Infinity,Infinity,Infinity];row.per[record.first]=1;
    let z;
    if(i===8)z=firstSieve(row,65000,850,1000000,balancedOrbits,true);
    else{
      try{z=firstSieve(row,251,15,100000,balancedOrbits);}
      catch(error){if(!String(error).includes('has not reached'))throw error;z=firstSieve(row,65000,850,100000,balancedOrbits);}
    }
    assert.deepEqual(z,receipt.single[i]);
    for(const x of z.solutions)result.add(x);
  }
}
assert.deepEqual([...result].map(BigInt).sort((u,v)=>u<v?-1:u>v?1:0).map(String),receipt.points.map(r=>r[0]));
for(const [x,y]of receipt.points){
  assert.equal(abc.reduce((v,a)=>v*(1n+a*BigInt(x)),1n),BigInt(y)**2n);
}
console.log('Verified the four inputs through 10^1000000 on the even Fibonacci example.');
