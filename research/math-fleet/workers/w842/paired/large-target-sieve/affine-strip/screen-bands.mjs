import { readFileSync } from "node:fs";

const rosterURL = new URL("../../affine-grid/all-c-targets-2598.json", import.meta.url);
const roster = new Set(JSON.parse(readFileSync(rosterURL, "utf8")));
const explicitWidths = new Map([[13,14],[17,22],[19,26],[23,44],[29,54],[31,58],
  [37,72],[41,90],[43,98],[47,124],[53,132]]);
const smallPrimes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59];

function requireTrue(ok, message) {
  if (!ok) throw new Error(message);
}

function isPrime(n) {
  if (!Number.isInteger(n) || n < 2) return false;
  for (let i = 2; i*i <= n; i++) if (n % i === 0) return false;
  return true;
}

function priorTarget(m) {
  if (roster.has(m)) return true;
  const nearest = Math.round((1 + Math.sqrt(1 + 8*m)) / 2);
  for (let k = Math.max(4, nearest - 2); k <= nearest + 2; k++) {
    const offset = m - k*(k-1)/2;
    if (offset >= 0 && offset <= 3) return true;
    if (k >= 5 && offset >= -2 && offset <= -1) return true;
    if (k >= 33 && offset >= -8 && offset <= -3) return true;
  }
  return false;
}

function safeWidth(a, width) {
  const wheel = smallPrimes.filter(p => p <= 11 && p < a);
  const period = wheel.reduce((v,p) => v*p,1);
  const flags = Array.from({length:period},(_,i) => Number(wheel.every(p => i%p !== 0)));
  function extrema(length) {
    let count = 0;
    for (let i=0; i<length; i++) count += flags[i%period];
    let low=count, high=count;
    for (let i=0; i<period; i++) {
      count += flags[(i+length)%period] - flags[i];
      low=Math.min(low,count);
      high=Math.max(high,count);
    }
    return {low,high};
  }
  const removed = smallPrimes.filter(p => p>11 && p<a)
    .reduce((total,p) => total+extrema(Math.ceil(width/p)).high,0);
  requireTrue(extrema(width).low > removed, "invalid wheel at " + a);
}

function strata(ratio) {
  const list = [];
  let preceding = 1;
  for (const [primeIndex,a] of smallPrimes.entries()) {
    if (a <= ratio) continue;
    const largeWidth = (BigInt(primeIndex)+1n)*2n**BigInt(primeIndex)+1n;
    if (a>12 && BigInt(preceding) > BigInt(ratio-1)*8n*BigInt(a*a)*largeWidth) {
      return {list, inductionPrime:a, inductionProduct:preceding, inductionWidth:String(largeWidth)};
    }
    const width=explicitWidths.get(a);
    requireTrue(width>0, "missing stratum at " + a);
    safeWidth(a,width);
    const u=a*width;
    let fixedPrime=u;
    while (!isPrime(fixedPrime)) fixedPrime++;
    requireTrue(fixedPrime*fixedPrime>=16*a*a, "fixed-prime square");
    const cutoff=Math.max(a*fixedPrime+u+2,Math.ceil(a*(u+1)/(a-ratio)),3*(u+1),u+a+2);
    list.push({a,width,fixedPrime,cutoff,preceding});
    preceding*=a;
    requireTrue(Number.isSafeInteger(preceding), "prime product precision");
  }
  throw new Error("insufficient prime strata");
}

function makeTables(limit) {
  const factor=new Uint32Array(limit+1), prime=new Uint32Array(limit+1);
  for (let p=2; p<=limit; p++) if (!factor[p]) {
    for (let t=p; t<=limit; t+=p) if (!factor[t]) factor[t]=p;
  }
  for (let i=2; i<=limit; i++) prime[i]=factor[i]===i ? i : prime[i-1];
  return {factor,prime};
}

// Each positive entry certifies an entire residue class up to its recorded total.
// The same r and q work for each smaller total in that class above the target.
function residueCaps(m, a, lowerRatio, upperRatio, tables) {
  const caps=new Uint32Array(a);
  const maxQ=Math.floor((m-2)/a);
  if (a*maxQ*maxQ+maxQ+2 <= lowerRatio*m) return caps;
  for (let r=1; r<=maxQ+1; r++) {
    const L=m-1-r;
    if (tables.factor[L]<=a) continue;
    const q=tables.prime[Math.floor((L-1)/a)];
    if (q<2 || r>q+1) continue;
    const limit=Math.min(upperRatio*m,1+r+a*Math.min(L-1,q*q));
    const residue=(r+1)%a;
    caps[residue]=Math.max(caps[residue],limit);
  }
  return caps;
}

export function screenBand(lowerRatio, upperRatio) {
  const strategy=strata(upperRatio);
  const limit=Math.max(...strategy.list.map(row=>row.cutoff));
  const tables=makeTables(limit);
  const holes=[], rows=[];
  for (const row of strategy.list) {
    const {a,cutoff,preceding}=row;
    let tested=0, primary=0, alternate=0, prior=0, moduloThree=0, missing=0;
    for (let m=Math.max(1565,Math.ceil(preceding/(upperRatio-1))); m<cutoff; m++) {
      const lo=Math.floor((lowerRatio-1)*m/preceding)+1;
      const hi=Math.floor((upperRatio-1)*m/preceding);
      if (lo>hi) continue;
      const count=hi-lo+1-Math.floor(hi/a)+Math.floor((lo-1)/a);
      tested+=count;
      if (priorTarget(m)) { prior+=count; continue; }
      const cache=new Map();
      function caps(size) {
        if (!cache.has(size)) cache.set(size,residueCaps(m,size,lowerRatio,upperRatio,tables));
        return cache.get(size);
      }
      const main=caps(a);
      for (let residue=1; residue<a; residue++) {
        const first=lo+(residue-lo%a+a)%a;
        if (first>hi) continue;
        const total=1+Math.floor((hi-first)/a);
        const ceiling=main[(m+first*preceding)%a];
        const lastIndex=Math.floor((ceiling-m)/preceding);
        const covered=Math.max(0,Math.min(total,1+Math.floor((lastIndex-first)/a)));
        primary+=covered;
        for (let t=first+covered*a; t<=hi; t+=a) {
          const g=t*preceding;
          if (g%3!==0) { moduloThree++; continue; }
          const c=m+g;
          let found=false;
          for (let other=2; other<=Math.floor(m/2); other++) {
            if (other===a) continue;
            const maxQ=Math.floor((m-2)/other);
            if (other>m/lowerRatio+1 && other*maxQ*maxQ+maxQ+2<c) break;
            if (caps(other)[c%other]>=c) { found=true; break; }
          }
          if (found) alternate++;
          else { holes.push([m,c]); missing++; }
        }
      }
    }
    requireTrue(tested===primary+alternate+prior+moduloThree+missing,"residue count");
    rows.push({...row,tested,primary,alternate,prior,moduloThree,missing});
  }
  return {lowerRatio,upperRatio,inductionPrime:strategy.inductionPrime,
    inductionProduct:strategy.inductionProduct,inductionWidth:strategy.inductionWidth,rows,holes};
}

export function relaxedWitness(m,c,tables) {
  for (let a=2; a<=Math.floor((m-2)/2); a++) {
    const high=Math.floor((c-2)/a);
    const maxQ=Math.floor((m-2)/a);
    for (let b=high, r=c-1-a*high; r<=maxQ+1; b--, r+=a) {
      const L=m-1-r;
      if (b<2 || b>=L) continue;
      const q=r===1 ? 0 : tables.prime[Math.floor((L-1)/a)];
      if (r===1 ? a>=L : q<2 || r>q+1 || b>q*q) continue;
      let divisor=false;
      for (let d=Math.ceil(L/b); d<=a; d++) if (L%d===0) {divisor=true;break;}
      if (!divisor) return {a,b,r,q};
    }
  }
  return null;
}

export function checkRelaxed(m,c,w) {
  const {a,b,r,q}=w, L=m-1-r;
  requireTrue(a>=2 && b>=2 && r>=1 && 1+a*b+r===c && L>0 && L<a*b,"total");
  for (let x=1; x<=a; x++) {
    requireTrue(L%x!==0 || L/x>b,"excluded product");
  }
  if (r===1) requireTrue(a<L,"two B points required");
  else requireTrue(isPrime(q) && r<=q+1 && b<=q*q && a*q<L,"affine capacity");
}

export function checkFifteen() {
  const {holes,...statistics}=screenBand(10,15);
  const tables=makeTables(Math.max(...holes.map(row=>row[0])));
  let oneColor=0, plane=0;
  for (const [m,c] of holes) {
    const w=relaxedWitness(m,c,tables);
    requireTrue(w!==null,"uncovered pair "+[m,c]);
    checkRelaxed(m,c,w);
    if (w.r===1) oneColor++; else plane++;
  }
  return {...statistics,relaxedOneColor:oneColor,relaxedPlane:plane,residual:0};
}

if (typeof process!=="undefined" && process.argv[1] &&
    import.meta.url===new URL(process.argv[1],"file://").href) {
  console.log(JSON.stringify(checkFifteen(),null,2));
}
