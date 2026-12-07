import { readFileSync } from 'node:fs';

function seventhAudit(rows, counts, fifth) {
  function demand(b, msg) { if (!b) throw new Error(msg); }
  const mod = (a,n) => ((a%n)+n)%n;
  function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
  function inverse(a,n) {
    let b=n, u=1, v=0;
    while (b) {
      const q=Math.floor(a/b);
      [a,b]=[b,a%b];
      [u,v]=[v,u-q*v];
    }
    demand(a===1, "inverse does not exist");
    return mod(u,n);
  }
  function powmod(a,k,n) {
    let v=1n;
    while (k) {
      if (k%2n) v=v*a%n;
      a=a*a%n; k/=2n;
    }
    return v;
  }
  function prime(p) {
    if (p<2) return false;
    for (let i=2;i*i<=p;i++) if (p%i===0) return false;
    return true;
  }
  const cyclotomic=new Map();
  function phi2(e) {
    if (cyclotomic.has(e)) return cyclotomic.get(e);
    let n=2n**BigInt(e)-1n;
    for (let d=1;d<e;d++) if (e%d===0) n/=phi2(d);
    cyclotomic.set(e,n);
    return n;
  }
  function strip(x,n) {
    let g;
    while ((g=gcd(x,n))>1n) x/=g;
    return x;
  }
  let nodes=0;
  function covers(classes) {
    nodes++;
    if (classes.some(([,n])=>n===1)) return true;
    if (!classes.length) return false;
    const primes=[2,3,5,7,11,13,17,19];
    const weights=primes.map(q=>classes.reduce((s,[a,n])=>s+(n%q===0?1/n:0),0));
    const best=Math.max(...weights);
    demand(best>0, "branching prime missing");
    const q=primes[weights.indexOf(best)];
    for (let r=0;r<q;r++) {
      const child=[];
      for (const [a,n] of classes) {
        if (n%q===0) {
          if (a%q===r) child.push([(a-r)/q,n/q]);
        } else child.push([mod((a-r)*inverse(q,n),n),n]);
      }
      if (!covers(child)) return false;
    }
    return true;
  }

  const projected=new Map(), original=[];
  for (const [e,residues] of rows) {
    for (const a of residues) {
      original.push([a,e]);
      const t=Number(gcd(49n,BigInt(e))), d=e/t;
      demand(d%7!==0, "a 7-factor survives the projection");
      if (mod(a-5,t)!==0) continue;
      const b=mod(((a-5)/t)*inverse(49/t,d),d);
      if (!projected.has(d)) projected.set(d,new Set());
      projected.get(d).add(b);
    }
  }
  const projectedRows=[...projected].flatMap(([d,rs])=>[...rs].map(a=>[a,d]));
  demand(covers(original) && covers(projectedRows), "FJL cover or projection incomplete");

  const M=BigInt(fifth.modulus), X=BigInt(fifth.seed);
  // Every old row comes from an actual divisor at l=28 with the old seed.
  const oldRows=[];
  for (const p of [5,7,11,13,19,23,89,673]) {
    const P=BigInt(p);
    demand(prime(p) && M%P===0n, "invalid old prime");
    const v=powmod(X,7n,P)*powmod(3n,28n,P)%P;
    let x=1n, a=-1, e=0;
    do {
      if ((v*x+1n)%P===0n) a=e;
      x=x*2n%P; e++;
    } while (x!==1n);
    demand(a>=0, "missing old congruence");
    oldRows.push([a,e,p]);
  }

  const fresh=new Map(), allocation=[];
  function addFresh(a,e) {
    demand(e%7!==0, "fresh prime order divisible by 7");
    if (!fresh.has(e)) fresh.set(e,new Set());
    fresh.get(e).add(mod(a,e));
  }
  for (const [a,e] of projectedRows) {
    if (a===88 && e===110) {
      // For j=0 mod 3, p=7 covers the first of these three classes.
      const k=190+a;
      demand(oldRows.some(([b,d,p])=>p===7 && 330%d===0 && mod(k-b,d)===0),
        "invalid subdivision");
      addFresh(k+110,330);
      addFresh(k+220,330);
      continue;
    }
    const k=190+a;
    if (oldRows.some(([b,d])=>e%d===0 && mod(k-b,d)===0)) continue;
    addFresh(k,e);
  }
  const extra=new Map([[22,[683]], [66,[20857]], [88,[353,2931542417]],
    [99,[153649,33057806959]], [100,[8101,268501]]]);
  for (const [e,residues] of [...fresh].sort((a,b)=>a[0]-b[0])) {
    const prim=strip(phi2(e),BigInt(e));
    let intersection=gcd(prim,M), bound=0;
    // Distinct primitive primes are all at least e+1.
    while (intersection>=BigInt(e+1)) { intersection/=BigInt(e+1); bound++; }
    const published=Number(counts[e]??0);
    let lower=Math.max(0,published-bound);
    const direct=extra.get(e)??[];
    let product=1n;
    for (const divisor of direct) {
      const f=BigInt(divisor);
      // A prime factor of each coprime integer is enough; primality of
      // these displayed integers is unnecessary.
      demand(f>1n && prim%f===0n && gcd(f,M*product)===1n, "bad primitive divisor");
      product*=f;
    }
    lower=Math.max(lower,direct.length);
    demand(lower>=residues.size, "fresh supply insufficient at order "+e);
    allocation.push({order:e,need:residues.size,publishedMinusBlocked:Math.max(0,published-bound),
      explicitCoprimeFactors:direct});
  }
  const finalRows=[...oldRows.map(([a,e])=>[a,e]),
    ...[...fresh].flatMap(([e,rs])=>[...rs].map(a=>[a,e]))];
  demand(covers(finalRows), "final seventh-root-compatible rows do not cover");
  return {originalRows:original.length,projectedRows:projectedRows.length,
    freshRows:[...fresh.values()].reduce((n,s)=>n+s.size,0), oldRows,
    inputProgression:"49*k+5", exponentTranslation:190, certifiedRow:28,
    commonDegree:7, transferableVerticalRows:"all prescribed multiples of 7",
    exactCoverNodes:nodes, allocation, rootSolved:false};
}

const read = path => JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8'));
console.log(JSON.stringify(seventhAudit(read('./r-table.json'), read('./r-prime-counts.json'),
  read('../fifth-cover/c4-verified.json')),null,2));
