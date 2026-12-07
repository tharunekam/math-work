import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const highest=7_998_338, goal=6_000_000, firstAnchor=400, lastAnchor=1_200;

function insist(ok,message) {
  if (!ok) throw new Error(message);
}

function primeTable(limit) {
  const isPrime=new Uint8Array(limit+1).fill(1);
  isPrime[0]=0;
  isPrime[1]=0;
  for (let p=2; p*p<=limit; p++) {
    if (isPrime[p]) for (let n=p*p; n<=limit; n+=p) isPrime[n]=0;
  }
  const previous=new Uint32Array(limit+1);
  for (let n=2; n<=limit; n++) previous[n]=isPrime[n]?n:previous[n-1];
  return {previous,isPrime};
}

function smallDivisorCandidates(low,high) {
  const least=new Uint16Array(high-low+1).fill(lastAnchor+1);
  // Descending overwrite leaves the smallest divisor at least four.
  // For anchors at least 400, a surviving L can have only 1,2,3 as
  // divisors at most its chosen anchor size.
  for (let d=lastAnchor; d>=4; d--) {
    for (let L=Math.floor(high/d)*d; L>=low; L-=d) least[L-low]=d;
  }
  const candidates=[];
  for (let L=high; L>=low; L--) {
    if (least[L-low]<=firstAnchor) continue;
    const divisor=L%3===0?3:L%2===0?2:1;
    candidates.push({L,divisor,next:least[L-low]});
  }
  return candidates;
}

function gapLimits(upper,lower,primes) {
  const endWitness=lower-2, maximumGap=511*upper;
  insist(maximumGap<2**32,"gap outside exact Uint32 range");
  const firstQ=primes.previous[Math.floor((upper-3)/(firstAnchor+1))];
  const bottom=upper-firstQ-2;
  insist(bottom<=endWitness,"empty search interval");
  const candidates=smallDivisorCandidates(bottom,endWitness),sets=[];
  for (let a=firstAnchor; a<=lastAnchor; a++) {
    const q=primes.previous[Math.floor((upper-3)/(a+1))], start=upper-q-2;
    if (start>endWitness) continue;
    insist(primes.isPrime[q] && a*q<start && start>=bottom,"prime field margin");
    const best=new Uint32Array(a);
    for (const {L,divisor,next} of candidates) {
      if (L<start) break;
      if (next<=a) continue;
      const cap=Math.min(maximumGap,a*q*q-L,Math.floor(((a-divisor)*L-1)/divisor));
      if (cap>best[L%a]) best[L%a]=cap;
    }
    const caps=new Uint32Array(a);
    let maximum=0;
    for (let h=0; h<a; h++) {
      caps[h]=best[(a-3*h%a)%a];
      maximum=Math.max(maximum,caps[h]);
    }
    sets.push({a,caps,maximum,prime:Boolean(primes.isPrime[a])});
  }
  return sets;
}

function mod(n,d) {
  return ((n%d)+d)%d;
}

function inverse(n,p) {
  let a=p,b=mod(n,p),x=0,y=1;
  while (b) {
    const t=Math.floor(a/b);
    [a,b]=[b,a-t*b];
    [x,y]=[y,x-t*y];
  }
  insist(a===1,"noncoprime basis");
  return mod(x,p);
}

function cover(sets,low,high,stats) {
  const first=Math.floor(low/3)+1, last=Math.floor(high/3), active=[];
  for (const s of sets) {
    if (s.maximum<=low) continue;
    const missing=[];
    for (let i=0; i<s.a; i++) if (s.caps[i]<high) missing.push(i);
    active.push({...s,missing});
  }
  active.sort((x,y)=>x.missing.length*y.a-y.missing.length*x.a || x.a-y.a);
  let product=1;
  for (const s of active) {
    if (!s.prime || s.missing.length!==1 || s.missing[0]!==0) continue;
    if (product>Math.floor(last/s.a)) {stats.productBands++;return;}
    product*=s.a;
  }
  const basis=active.filter(x=>x.prime).slice(0,3);
  insist(basis.length===3,"too few CRT primes");
  const [A,B,C]=basis, AB=A.a*B.a, period=AB*C.a;
  const invB=inverse(A.a,B.a),invC=inverse(AB,C.a);
  stats.crtBands++;
  for (const x of A.missing) for (const y of B.missing) {
    const xy=x+A.a*mod((y-x)*invB,B.a);
    for (const z of C.missing) {
      const residue=xy+AB*mod((z-xy)*invC,C.a);
      for (let h=residue+Math.ceil((first-residue)/period)*period; h<=last; h+=period) {
        stats.testedGaps++;
        const g=3*h;
        let hit=false;
        for (const s of active) {
          if (s.caps[h%s.a]>=g) {hit=true;break;}
        }
        if (!hit) throw new Error("uncovered gap "+g);
      }
    }
  }
}

// The four block boundaries make the endpoint file reproducible without any
// search or timing information. Each proposed row passed its first width.
export function generateEndpoints() {
  const lines=["upperTarget,lowerTarget"];
  let upper=highest;
  for (const blockEnd of [7_500_000,7_000_000,6_500_000,goal]) {
    while (upper>=blockEnd) {
      const lower=Math.max(blockEnd,upper-Math.max(1,Math.floor(upper/1800)));
      lines.push(upper+","+lower);
      upper=lower-1;
    }
  }
  return lines.join("\n")+"\n";
}

export function verifyRange(csv) {
  const rows=csv.trimEnd().split("\n");
  insist(rows.shift()==="upperTarget,lowerTarget","CSV header");
  const primes=primeTable(Math.floor(highest/(firstAnchor+1))+1);
  const stats={productBands:0,crtBands:0,testedGaps:0};
  let expected=highest,maxPerRow=0;
  for (const row of rows) {
    const values=row.split(",").map(Number);
    insist(values.length===2 && values.every(Number.isSafeInteger),"endpoint columns");
    const [upper,lower]=values;
    insist(upper===expected && goal<=lower && lower<=upper,"target interval");
    const limits=gapLimits(upper,lower,primes);
    const min=399*lower, max=511*upper, step=Math.ceil((max-min)/5);
    const before=stats.testedGaps;
    for (let g=min; g<max; g+=step) cover(limits,g,Math.min(g+step,max),stats);
    maxPerRow=Math.max(maxPerRow,stats.testedGaps-before);
    expected=lower-1;
  }
  insist(expected===goal-1,"incomplete lower endpoint");
  return {upper:highest,lower:goal,rows:rows.length,firstAnchor,lastAnchor,
    maxPerRow,...stats,endpointSHA256:createHash("sha256").update(csv).digest("hex")};
}

if (typeof process!=="undefined" && process.argv[1] &&
    import.meta.url===new URL(process.argv[1],"file://").href) {
  const csv=readFileSync(new URL("./six-million.csv",import.meta.url),"utf8");
  insist(generateEndpoints()===csv,"regenerated endpoint schedule");
  console.log(JSON.stringify(verifyRange(csv),null,2));
}
