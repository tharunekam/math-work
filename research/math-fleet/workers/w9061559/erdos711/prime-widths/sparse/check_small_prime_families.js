"use strict";
/* Exact finite six-prime formula and independently checked all-integer examples. */
function primesUpTo(n) {
  const isPrime = new Uint8Array(n + 1).fill(1);
  isPrime[0] = isPrime[1] = 0;
  for (let i = 2; i * i <= n; i++) {
    if (isPrime[i])
      for (let j = i * i; j <= n; j += i) isPrime[j] = 0;
  }
  return Array.from(isPrime, (v, i) => v ? i : 0).filter(Boolean);
}

function equalGapPairs(n, count=3) {
  const primes = primesUpTo(n).reverse(), byGap = new Map();
  for (let i = 0; i < primes.length; i++) {
    const lower = primes[i];
    for (let j = 0; j < i; j++) {
      const upper = primes[j], gap = upper - lower;
      if (!byGap.has(gap)) byGap.set(gap, []);
      const pairs = byGap.get(gap);
      pairs.push([lower, upper]);
      const picked = [], used = new Set();
      for (let index = pairs.length - 1; index >= 0; index--) {
        const [a, b] = pairs[index];
        if (used.has(a) || used.has(b)) continue;
        used.add(a);
        used.add(b);
        picked.push([a, b]);
        if (picked.length === count) return {least: lower, gap, pairs: picked};
      }
    }
  }
  return null;
}

function brutePairs(n) {
  const primes = primesUpTo(n);
  const gaps = new Map();
  for (const a of primes) for (const b of primes) {
    if (b <= a) continue;
    const d = b - a;
    if (!gaps.has(d)) gaps.set(d, []);
    gaps.get(d).push([a,b]);
  }
  let best = 0;
  for (const list of gaps.values()) {
    for (let i = 0; i < list.length; i++)
      for (let j = i + 1; j < list.length; j++)
        for (let k = j + 1; k < list.length; k++) {
          const six = [...list[i], ...list[j], ...list[k]];
          if (new Set(six).size === 6) best = Math.max(best, Math.min(...six));
        }
  }
  return best;
}

function extendedGcd(a, b) {
  if (b === 0n) return [a, 1n, 0n];
  const [d, x, y] = extendedGcd(b, a % b);
  return [d, y, x - (a / b) * y];
}

function certificate(n) {
  const {least, gap, pairs} = equalGapPairs(n);
  const labels = [...pairs.map(e => e[1]), ...pairs.map(e => e[0])];
  const first = [least-gap,least-gap,least-gap,least,least,least];
  const width = 3*least, sites = new Set();
  if (width <= 2*n) throw Error("formula outside certified range");
  let start = 0n, period = 1n;
  for (let i=0; i<6; i++) {
    const p=BigInt(labels[i]);
    const [g,inv]=extendedGcd(period,p);
    if (g!==1n) throw Error("CRT moduli");
    const step=((-BigInt(first[i])-start)*inv%p+p)%p;
    start += step*period;
    period *= p;
  }
  for (const p of labels) {
    const a=p-Number(start%BigInt(p));
    let count=0;
    for(let x=a; x<width; x+=p) { count++; sites.add(x); }
    if(count!==2) throw Error("row has unexpected hits");
  }
  if(sites.size!==5) throw Error("Hall obstruction missing");
  return {n,least,gap,labels,sites:[...sites].sort((a,b)=>a-b),width,
          start:start.toString(),period:period.toString()};
}

function allRowAssignment(item) {
  const {n,width}=item, X=BigInt(item.start);
  const owner=new Int32Array(width+1).fill(-1), match=new Int32Array(n);
  const seen=new Int32Array(width+1).fill(-1);
  const first=Array.from({length:n},(_,i)=>i+1-Number(X%BigInt(i+1)));
  function augment(i,epoch) {
    for (let x=first[i];x<=width;x+=i+1) {
      if (seen[x]===epoch) continue;
      seen[x]=epoch;
      const previous=owner[x];
      if (previous<0 || augment(previous,epoch)) {
        owner[x]=i; match[i]=x; return true;
      }
    }
    return false;
  }
  for (let i=n-1;i>=0;i--) if (!augment(i,i)) throw Error("no full matching");
  if (new Set(match).size!==n || !match.every((x,i)=>
    x>=1 && x<=width && (X+BigInt(x))%BigInt(i+1)===0n))
    throw Error("invalid representative");
  return {count:n,assignedSix:item.labels.map(p=>match[p-1])};
}

function fiveRowFormula(n) {
  const primes=primesUpTo(n), largest=primes.at(-1), second=primes.at(-2);
  if(second<5)throw Error("five-row range");
  const rectangle=equalGapPairs(second,2), Q=rectangle?.least??0;
  return {n,largest,second,Q,width:Math.max(largest,2*second,Math.min(3*Q,largest+Q)),
          pairs:rectangle?.pairs??[]};
}

function checkFiveExample() {
  const X=1384479856n, ps=[103,107,109,113,127];
  const first=ps.map(p=>p-Number(X%BigInt(p)));
  const slots=ps.map((p,i)=>{
    const out=[];
    for(let x=first[i];x<=230;x+=p)out.push(x);
    return out;
  });
  const occupied=new Set(slots.flat().filter(x=>x<=229));
  const assignment=[206,99,103,212,230];
  if(occupied.size!==4 || new Set(assignment).size!==5 ||
      !assignment.every((x,i)=>slots[i].includes(x)))throw Error("five-row example");
  const bound=fiveRowFormula(127);
  if(bound.width!==230)throw Error("formula at 127");
  return {start:X.toString(),primes:ps,first,sitesThrough229:[...occupied].sort((a,b)=>a-b),
          assignmentAt230:assignment,formula:bound};
}

for (let n=6; n<=250; n++) {
  if ((equalGapPairs(n)?.least??0)!==brutePairs(n)) throw Error("gap scan disagrees");
}
const samples=[250,500,1000,1200,1385,2000,2409,5000,10000,100000,1000000]
  .map(certificate);
for (const sample of samples)
  if ([1200,2000,10000].includes(sample.n)) sample.allRows=allRowAssignment(sample);
console.log(JSON.stringify({exhaustiveSmallCutoffs:245,fivePrimeExample:checkFiveExample(),samples},null,2));
