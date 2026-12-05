import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
function finiteCertificate(rowIndices, parity, ceiling, budget) {
  const fib = [0n, 1n];
  while (fib.length <= Math.max(ceiling, ...rowIndices)) fib.push(fib.at(-2)+fib.at(-1));
  const shifts = [...new Set(rowIndices.flatMap(s => fib.slice(2, ceiling+1)
    .filter(y => Number((fib[s]+y)%2n)!==parity && ((fib[s]|y)&1n)).map(y => fib[s]+y*y)))]
    .sort((a,b)=>a<b?-1:a>b?1:0);
  const bits = shifts.map((_,i)=>1n<<BigInt(i));
  const full = (1n << BigInt(bits.length)) - 1n;
  function count(x) {let n=0;while(x){n++;x&=x-1n}return n}
  function gcd(a,b) {if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a}
  function power(a,e,m) {let r=1n;while(e){if(e&1n)r=r*a%m;a=a*a%m;e>>=1n}return r}
  const cachePrime = new Map();
  function certifiedPrime(p) {
    if (cachePrime.has(p)) return cachePrime.get(p);
    if (p>=(1n<<64n)) return false;
    let d=p-1n,h=0;
    while(!(d&1n)){h++;d>>=1n}
    const answer=[2n,325n,9375n,28178n,450775n,9780504n,1795265022n].every(w=>{
      if(w%p===0n)return true;
      let z=power(w,d,p);
      if(z===1n||z===p-1n)return true;
      for(let i=1;i<h;i++){z=z*z%p;if(z===p-1n)return true}
      return false;
    });
    cachePrime.set(p,answer);
    return answer;
  }
  const labels=new Map();
  function primeGroup(p) {
    if(labels.has(p))return labels.get(p);
    const buckets=new Map();
    for(let i=0;i<shifts.length;i++){
      const r=shifts[i]%p;
      buckets.set(r,(buckets.get(r)??0n)|bits[i]);
    }
    const many=[...buckets.values()].filter(m=>count(m)>1);
    const o={p,tag:1n<<BigInt(labels.size),buckets,many,largest:many.reduce((a,m)=>Math.max(a,count(m)),1)};
    labels.set(p,o);
    return o;
  }
  const small=[];
  for(let q=3;q<=401;q+=2)if(!small.some(o=>q%Number(o.p)===0))small.push(primeGroup(BigInt(q)));
  const pair=shifts.map(()=>[]), wild=new Set();
  for(let i=1;i<shifts.length;i++)for(let j=0;j<i;j++){
    let d=shifts[i]-shifts[j], choices=[];
    while(!(d&1n))d>>=1n;
    for(const o of small)if(d%o.p===0n){
      choices.push([o.tag,o.buckets.get(shifts[i]%o.p)]);
      while(d%o.p===0n)d/=o.p;
    }
    if(d>1n){
      let block=[[d,0n]];
      for(let h=0;h<shifts.length;h++){
        const next=[];
        for(const [u,mask]of block){
          const g=gcd(shifts[h]-shifts[i],u);
          if(g===1n)next.push([u,mask]);
          else if(g===u)next.push([u,mask|bits[h]]);
          else {
            let rest=u, common=g;
            while(common>1n){rest/=common;common=gcd(rest,g)}
            if(rest>1n)next.push([rest,mask]);
            next.push([u/rest,mask|bits[h]]);
          }
        }
        block=next;
      }
      for(const [u,m] of block){
        if(certifiedPrime(u))choices.push([primeGroup(u).tag,m]);
        else {wild.add(m);choices.push([0n,m])}
      }
    }
    pair[i][j]=choices;
  }
  const groups=[...labels.values()].map(o=>({q:String(o.p),bins:[...o.buckets].filter(z=>count(z[1])>2).map(([r,m])=>[String(r),m,count(m)])})).filter(o=>o.bins.length);
  for(const m of wild)if(count(m)>2)groups.push({q:"unlabeled",bins:[["",m,count(m)]]});
  let nodes=0,cutoffs=0;const used=new Set();let answer=null;
  function visit(mask,remaining,left,path){
    nodes++;const total=count(mask);if(total<=2*left){answer={path,uncovered:shifts.filter((x,i)=>mask&bits[i]).map(String),freePairs:left};return true}
    if(!left||!remaining.length)return false;
    const active=[];
    for(const g of remaining){const bins=[];let max=2;
      for(const [r,m,sz]of g.bins){const hit=m&mask,c=count(hit);if(c>2){bins.push([r,hit,c]);max=Math.max(c,max)}}
      if(bins.length)active.push({q:g.q,ref:g,bins,cap:max});
    }
    if(!active.length)return false;
    active.sort((a,b)=>b.cap-a.cap||a.bins.length-b.bins.length);
    const top=active.slice(0,left).reduce((a,o)=>a+o.cap-2,2*left);
    if(top<total){cutoffs++;return false}
    const o=active[0],rest=active.slice(1).map(x=>x.ref);
    const next=active[left]?.cap??2;
    const add=top-o.cap;
    for(const [r,hit,c]of o.bins.sort((a,b)=>b[2]-a[2])){
      if(c+add<total)break;
      if(visit(mask&~hit,rest,left-1,[...path,[o.q,r,c]]))return true;
    }
    return add+next>=total && visit(mask,rest,left,path);
  }
  return {feasible:visit(full,groups,budget,[]),answer,nodes,cutoffs,groups:groups.length,shifts:shifts.length};
}
function certifyPrime(cert){
 const p=BigInt(cert.p),g=BigInt(cert.generator);
 const pow=(b,e)=>{let y=1n;while(e){if(e&1n)y=y*b%p;b=b*b%p;e>>=1n}return y};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 let prod=1n;for(const [raw,e]of cert.factors){const q=BigInt(raw);assert.ok(q>1n);for(let d=2n;d*d<=q;d++)assert.notEqual(q%d,0n);assert.ok(e>0);prod*=q**BigInt(e);assert.equal(gcd(pow(g,(p-1n)/q)-1n,p),1n)}
 assert.equal(prod,p-1n);assert.equal(pow(g,p-1n),1n);return p;
}
const d=JSON.parse(readFileSync(new URL('./odd-four-eleven.json',import.meta.url)));
const p=certifyPrime(d.primality),z=finiteCertificate(d.rows,d.parity,d.T,d.k);
assert.equal(z.feasible,false);assert.equal(z.nodes,d.search_nodes);assert.equal(z.shifts,d.shift_count);
const F=[0n,1n];while(F.length<=d.T)F.push(F.at(-1)+F.at(-2));const n=BigInt(d.first.n),a=BigInt(d.first.residue),M=BigInt(d.first.modulus);
assert.equal(n%M,a);let prod=2n;const qs=new Set();for(const [qq,rr]of d.first.lower_cover){const q=BigInt(qq);assert(!qs.has(q));qs.add(q);for(let j=2n;j*j<=q;j++)assert.notEqual(q%j,0n);assert.equal(a%q,BigInt(rr));prod*=q}assert.equal(prod,M);
const earlier=new Set();for(const s of d.rows)for(let t=2;t<d.T;t++){if(!(F[t]&1n))continue;const h=F[s]+F[t]**2n;earlier.add(h);assert.ok([...qs].some(q=>n-h>q&&(n-h)%q===0n))}
assert.equal(earlier.size,d.first.distinct_shifts_before);assert.equal(n,p+F[d.first.s]+F[d.T]**2n);assert.equal(p%2n,1n);
console.log(JSON.stringify({search:z,first:d.first,verified_prime:String(p)}));
