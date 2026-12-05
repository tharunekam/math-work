import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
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
function auditProgression(rows,e,T,model){
  const ps=model.map(([q,r])=>[BigInt(q),BigInt(r)]);let M=2n,a=BigInt(e);
  for(const [p,r]of ps){if(p<=2n)throw Error('odd prime required');for(let l=2n;l*l<=p;l++)if(p%l===0n)throw Error('composite label');let i=0n;while((a+M*i)%p!==r){if(i++>=p)throw Error('CRT mismatch')}a+=i*M;M*=p;}
  const F=[0n,1n];while(F.length<=Math.max(T+2,...rows)+30)F.push(F.at(-2)+F.at(-1));
  const gcd=(x,y)=>y?gcd(y,x%y):x;
  for(const [p]of ps)if(F[T]%p!==0n||F[T+1]%p!==1n)throw Error('period mismatch '+p);
  const equal=[],escape=[];let covered=0;
  for(const s of rows)for(let t=0;t<T;t++){const h=F[s]+F[t]**2n;if(Number(h%2n)===e||!((F[s]|F[t])&1n))continue;
    if(gcd((a-h%M+M)%M,M)===1n)throw Error('unit in covered rows');covered++;
    for(const [p]of ps)if(((h+p)%M)===a)equal.push([s,t,String(p)]);
  }
  for(let s=2;s<=30;s++)for(let t=2;t<T+2;t++){const h=F[s]+F[t]**2n;if(Number(h%2n)===e||!((F[s]|F[t])&1n))continue;if(gcd((a-h%M+M)%M,M)===1n){escape.push([s,t,String(h)]);break;}}
  return {rows,parity:e,T,model,a:String(a),M:String(M),covered,equal,first_escape:escape[0]};
}
function sharpFirst(rows,e,T,cover){const F=[0n,1n];while(F.length<=Math.max(T,...rows))F.push(F.at(-1)+F.at(-2));
const ps=cover.map(z=>z.map(BigInt));let a=BigInt(e),M=2n;for(const [q,r]of ps){let j=0n;while((a+j*M)%q!==r){j++;if(j>=q)throw Error("CRT")}a+=M*j;M*=q}
const good=(h)=>ps.every(([q,r])=>h%q!==r);const earlier=new Set(),at=[];for(let t=2;t<=T;t++)for(const s of rows){const h=F[s]+F[t]**2n;if(Number(h%2n)===e||!((F[s]|F[t])&1n))continue;if(t<T){if(good(h))throw Error("earlier unit");earlier.add(h)}else if(good(h))at.push([s,h]);}
if(!at.length)throw Error("no unit");const [s,h]=at[0],primeTrial=p=>{if(p<2n)return false;if(p%2n===0n)return p===2n;for(let d=3n;d*d<=p;d+=2n)if(p%d===0n)return false;return true};let p=(a-h%M+M)%M;while(!primeTrial(p))p+=M;const n=h+p;for(const z of earlier){if(n-z<=20641n||!ps.some(([q])=>(n-z)%q===0n))throw Error("proper divisor failure")}
return {modulus:String(M),residue:String(a),lower_cover:cover,distinct_shifts_before:earlier.size,new_unit_shifts:at.map(([s,h])=>[s,String(h)]),n:String(n),s,t:T,prime:String(p),p_checked_by_trial_division:true}}
const d=JSON.parse(readFileSync(new URL("./four-rows.json",import.meta.url)));
assert.deepEqual(finiteCertificate(d.rows,d.parity,d.first_square_index,d.budget),d.universal);
assert.equal(d.universal.feasible,false);
assert.deepEqual(sharpFirst(d.rows,d.parity,d.first_square_index,d.sharp.lower_cover),d.sharp);
for(const v of [d.even_impossible,d.odd_thirteen_impossible]){
  assert.deepEqual(auditProgression(v.rows,v.parity,v.T,v.model),v); assert.equal(v.equal.length,0);
}
console.log(JSON.stringify(d));
