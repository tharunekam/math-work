#!/usr/bin/env node
/** Compute separated witnesses then exhaust every permitted residue choice.
 * Arguments are the hint file, weight, linear and square index caps, input
 * parity, output JSON, and one or more maximal normalized conductors. */
import {readFileSync,writeFileSync} from "node:fs";
function requireTrue(value, message) {
    if (!value) throw new Error(message);
}

function gcd(a, b) {
    while (b !== 0n) [a, b] = [b, a % b];
    return a < 0n ? -a : a;
}

function fibPair(n) {
    if (n === 0) return [0n, 1n];
    const [a,b] = fibPair(Math.floor(n/2));
    const c = a*(2n*b-a);
    const d = a*a+b*b;
    return n%2 ? [d,c+d] : [c,d];
}

function smallPrimes(limit) {
    const composite = new Uint8Array(limit+1), primes = [];
    for (let p=2; p<=limit; ++p) {
        if (composite[p]) continue;
        primes.push(p);
        for (let k=p*p; k<=limit; k+=p) composite[k]=1;
    }
    return primes;
}

function maximalConductors(weight) {
    const primes = smallPrimes(2*weight+1).filter(p=>p>2);
    const all = new Set();
    function extend(value, budget, i) {
        if (i === primes.length) {
            all.add(value);
            return;
        }
        const p = primes[i];
        for (let used=0; used<=budget; used+=(p-1)/2) {
            extend(value, budget-used, i+1);
            value *= p;
        }
    }
    extend(1, weight-1, 0);
    for (let v=1; v<=weight; ++v) extend(2**v, weight-v, 0);
    const sorted=[...all].sort((a,b)=>a-b);
    return sorted.filter(m=>!sorted.some(k=>k>m && k%m===0));
}

function factorCases(weight, hints) {
    const primes = smallPrimes(1000000);
    for (const p of hints) {
        requireTrue(p>1000000 && p<=1e12, "Extra prime outside trial range");
        requireTrue(!primes.some(q=>q*q<=p && p%q===0), "Composite extra factor");
    }
    const pool = [...primes, ...new Set(hints)].map(BigInt);
    const cases = new Map();
    let joint = 1n;
    for (const m of maximalConductors(weight)) {
        const [a,b] = fibPair(6*m);
        let rem=gcd(a,b-1n), count=0, ps=[];
        for (const p of pool) {
            if (rem%p!==0n) continue;
            if (p!==2n) { ++count; ps.push(Number(p)); }
            while (rem%p===0n) rem/=p;
        }
        let wildcardCount=0;
        for (let n=rem; n>1000000n; n/=1000001n) ++wildcardCount;
        cases.set(m,{rem,count,wildcardCount,ps});
        joint = joint/gcd(joint,rem)*rem;
    }
    return {cases,joint};
}

function checkPairs(points, modulus, parity, requireUnit=true) {
    const largest = points.reduce((m,[s,t])=>Math.max(m,s,t),0);
    const f=[0n,1n];
    for (let i=2; i<=largest; ++i) f.push(f[i-1]+f[i-2]);
    const shifts=points.map(([s,t])=>{
        requireTrue(s>=2 && t>=2, "Index below 2");
        const odd=Number(f[s]%2n+f[t]%2n);
        requireTrue(odd>0 && odd%2!==parity, "Wrong Fibonacci parity");
        return f[s]+f[t]**2n;
    });
    requireTrue(new Set(shifts).size===shifts.length, "Duplicate integer shift");

    // A binary carry tree combines similarly sized factors before reduction.
    // All reductions occur in Z/modulus. One final GCD tests the full product.
    const bits=modulus.toString(2).length;
    const exponent=Math.round(Math.log2(bits/Math.max(150,largest/1.7)));
    const block=2**Math.max(4,Math.min(9,exponent));
    let slots=[], used=0, residue=1n, pairs=0;
    function flush() {
        if (!used) return;
        let product=1n;
        for (const entry of slots) if (entry!=null) product*=entry;
        residue=residue*(product%modulus)%modulus;
        slots=[];
        used=0;
    }
    for (let i=1; i<shifts.length; ++i) {
        for (let j=0; j<i; ++j) {
            let p=shifts[i]-shifts[j];
            if (p<0n) p=-p;
            let k=0;
            while (slots[k]!=null) {
                p*=slots[k];
                slots[k]=null;
                ++k;
            }
            slots[k]=p;
            ++pairs;
            if (++used===block) flush();
        }
    }
    flush();
    const divisor=gcd(modulus,residue);
    if (requireUnit) requireTrue(divisor===1n, "Nonunit pair difference");
    requireTrue(pairs===shifts.length*(shifts.length-1)/2, "Incomplete pair count");
    return {points:shifts.length, product_block:block, pairs, gcd:String(divisor),
            remainder_mod_1000000007:Number(residue%1000000007n)};
}


function grid(parity,smax,tmax) {
  const f=[0n,1n];
  for (let i=2; i<=Math.max(smax,tmax); ++i) f.push(f[i-1]+f[i-2]);
  const table=new Map();
  for (let s=2; s<=smax; ++s) for (let t=2; t<=tmax; ++t) {
    const odds=Number(f[s]%2n+f[t]%2n);
    if (!odds || odds%2===parity) continue;
    const v=f[s]+f[t]**2n;
    if (!table.has(v)) table.set(v,[s,t]);
  }
  return [...table.values()];
}
function choose(points,divisor,parity) {
  if (divisor===1n) return points;
  let bound=0;
  for (const [s,t] of points) bound=Math.max(bound,s,t);
  const f=[0n,1n];
  for (let i=2;i<=bound;++i) f.push(f[i-1]+f[i-2]);
  const perm=points.slice();
  let seed=125409+parity;
  for (let i=perm.length-1;i>0;--i) {
    seed^=seed<<13; seed^=seed>>>17; seed^=seed<<5;
    const j=(seed>>>0)%(i+1);
    [perm[i],perm[j]]=[perm[j],perm[i]];
  }
  const accepted=[], vals=[];
  for (const [s,t] of perm) {
    const x=f[s]+f[t]**2n;
    let product=1n,small=1n,used=0;
    for (const y of vals) {
      small*=x-y;
      if (++used===16) {
        product=product*(small%divisor)%divisor;
        small=1n;used=0;
      }
    }
    if (gcd(product*(small%divisor)%divisor,divisor)===1n) {
      vals.push(x);accepted.push([s,t]);
    }
  }
  return accepted;
}
function residueCover(points, primes, wildcardBudget, opts={}) {
  let bound=0;
  for (const [s,t] of points) bound=Math.max(bound,s,t);
  const f=[0n,1n];
  for (let i=2;i<=bound;++i) f.push(f[i-1]+f[i-2]);
  const values=points.map(([s,t])=>f[s]+f[t]**2n);
  if (new Set(values).size!==points.length) throw new Error("Duplicate shift");
  const columns=primes.map(prime=>{
    const p=BigInt(prime), v=values.map(x=>Number(x%p));
    const labels=[...new Set(v)].sort((a,b)=>a-b);
    const code=new Map(labels.map((r,i)=>[r,i]));
    return {width:labels.length, entries:Uint16Array.from(v,r=>code.get(r))};
  });
  return coverColumns(points.length,columns,wildcardBudget,opts);
}
function coverColumns(N,columns,wildcardBudget,opts={}) {
  const start=Date.now();
  let nodes=0,cuts=0,injective=0,individual=0;
  function visit(rows,ids,w) {
    if (++nodes>(opts.maxNodes??1e7) || (opts.ms && Date.now()-start>opts.ms))
      throw new Error("Search bound reached");
    const n=rows.length, active=[],mapped=[],mult=[],hist=[],allow=[];
    if (n<=w) return true;
    for (const id of ids) {
      const c=columns[id],v=Uint16Array.from(rows,r=>c.entries[r]);
      const count=new Uint16Array(c.width);
      let repeated=false;
      for (const k of v) if (++count[k]===2) repeated=true;
      if (!repeated) {
        ++injective;
        if (++w>=n) return true;
      } else {
        active.push(id);mapped.push(v);mult.push(count);
        hist.push(new Uint32Array(c.width));allow.push(new Uint8Array(c.width).fill(1));
      }
    }
    if (!active.length) return false;
    const K=active.length,weight=new Uint32Array(n).fill(256),load=new Uint16Array(n);
    const peak=new Uint32Array(K),weightCount=new Uint16Array(4097);
    for (let k=0;k<(opts.rounds??32);++k) {
      load.fill(0);weightCount.fill(0);
      let total=0,capacity=0;
      for (const v of weight) { total+=v; ++weightCount[v]; }
      if (w) {
        let threshold=4096,ties=w;
        while (threshold>0 && weightCount[threshold]<ties) ties-=weightCount[threshold--];
        for (let i=0;i<n;i++) {
          if (weight[i]>threshold || (weight[i]===threshold && ties-->0)) {
            capacity+=weight[i]; ++load[i];
          }
        }
      }
      for (let j=0;j<K;++j) {
        const h=hist[j],v=mapped[j],ok=allow[j];
        h.fill(0);
        for (let i=0;i<n;++i) h[v[i]]+=weight[i];
        let best=-1;
        for (let k=0;k<h.length;++k) if (ok[k]&&(best<0||h[k]>h[best])) best=k;
        if (best<0) { ++cuts;return false; }
        peak[j]=h[best];capacity+=peak[j];
        for (let i=0;i<n;++i) if (v[i]===best) ++load[i];
      }
      if (capacity<total) { ++cuts;return false; }
      for (let j=0;j<K;++j) {
        const h=hist[j],ok=allow[j],rest=capacity-peak[j];
        for (let k=0;k<h.length;++k) if (rest+h[k]<total) ok[k]=0;
      }
      if (k+1===(opts.rounds??32) || (k===0 && capacity>2*total)) break;
      for (let i=0;i<n;++i) {
        if (!load[i]) weight[i]=Math.min(4096,weight[i]+Math.max(1,weight[i]>>2));
        else if (load[i]>1) weight[i]=Math.max(4,Math.floor(4*weight[i]/(3+load[i])));
      }
    }
    let pivot=-1,options;
    for (let j=0;j<K;++j) {
      const choices=[],inc=mult[j],ok=allow[j];
      let any=false,one=false;
      for (let k=0;k<inc.length;++k) if (ok[k]) {
        any=true;
        if (inc[k]>1) choices.push(k);
        else if (inc[k]===1) one=true;
      }
      if (!any) { ++cuts;return false; }
      if (one || !choices.length) choices.push(-1);
      if (pivot<0 || choices.length<options.length ||
          (choices.length===options.length && peak[j]>peak[pivot])) {
        pivot=j;options=choices;
      }
    }
    const next=active.filter((_,index)=>index!==pivot),v=mapped[pivot],h=hist[pivot];
    options.sort((a,b)=>(b<0?0:h[b])-(a<0?0:h[a]));
    for (const k of options) {
      if (k<0) {
        ++individual;
        if (visit(rows,next,w+1)) return true;
      } else if (visit(rows.filter((_,i)=>v[i]!==k),next,w)) return true;
    }
    return false;
  }
  const feasible=visit(Uint16Array.from({length:N},(_,i)=>i),Array.from({length:columns.length},(_,i)=>i),wildcardBudget);
  return {feasible,nodes,cuts,injective,individual};
}
const [hintFile,weightArg,sArg,tArg,pArg,outFile,...mArgs]=process.argv.slice(2);
if (!outFile || !mArgs.length) throw new Error("Usage: node search-conductor-window.mjs HINTS WEIGHT SMAX TMAX PARITY OUTPUT M...");
const rank=Number(weightArg),smax=Number(sArg),tmax=Number(tArg),parity=Number(pArg);
requireTrue(parity===0||parity===1,"Invalid parity");
const {cases}=factorCases(rank,JSON.parse(readFileSync(hintFile,"utf8")));
const data=grid(parity,smax,tmax),runs=[];
for (const label of mArgs) {
  const m=Number(label),current=cases.get(m);
  requireTrue(!!current,"Conductor is not maximal");
  const discriminant=checkPairs(data,current.rem,parity,false);
  const points=choose(data,BigInt(discriminant.gcd),parity);
  const separation=checkPairs(points,current.rem,parity);
  const result=residueCover(points,current.ps,current.wildcardCount);
  const row={m,rank,parity,smax,tmax,n:points.length,quota:current.wildcardCount,primes:current.ps.length,
        discriminant, separation, ...result};
  runs.push(row);
  writeFileSync(outFile,JSON.stringify(runs,null,2)+"\n");
  console.log(JSON.stringify({m,n:row.n,feasible:row.feasible,nodes:row.nodes,cuts:row.cuts}));
}
