import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const top = 11_999_742;
const ratios = [400, 200, 100, 60, 40, 25];

function requireTrue(ok, message) {
  if (!ok) throw new Error(message);
}

function isPrime(n) {
  if (n < 2) return false;
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
  return true;
}

function remainder(value, modulus) {
  return ((value % modulus) + modulus) % modulus;
}

function inverse(value, p) {
  for (let i = 1; i < p; i++) if (value * i % p === 1) return i;
  throw new Error("CRT modulus is not coprime");
}

function previousPrime(limit) {
  while (!isPrime(limit) && limit > 2) limit--;
  return limit;
}

function gapLimits(a, byResidue) {
  const caps = new Float64Array(a);
  let maximum = 0;
  for (let h = 0; h < a; h++) {
    caps[h] = byResidue[remainder(-3*h,a)];
    maximum = Math.max(maximum,caps[h]);
  }
  return {a, caps, maximum, prime:isPrime(a)};
}

function roughLimits(ratio, end, q, z, maxAnchor) {
  const low = end-q-2;
  requireTrue(isPrime(q) && q*q >= end && maxAnchor*q < low, "prime field margin");
  requireTrue(low > maxAnchor && low <= z && z+2 <= end, "rough interval bounds");
  const topOdd = z%2 ? z : z-1;
  const size = Math.floor((topOdd-low)/2)+1;
  const marked = new Uint8Array(size);
  for (let p = 3; p <= maxAnchor; p += 2) if (isPrime(p)) {
    let multiple = Math.floor(topOdd/p)*p;
    if (multiple%2 === 0) multiple -= p;
    for (let j = (topOdd-multiple)/2; j<size; j+=p) marked[j] = 1;
  }
  const witnesses = [];
  for (let j = 0; j < size; j++) {
    if (!marked[j]) witnesses.push(topOdd-2*j);
  }
  const result = [];
  for (let a = 2; a <= maxAnchor; a++) {
    if (a%3 === 0 || (!isPrime(a) && a < ratio-60)) continue;
    const byResidue = new Float64Array(a);
    const bound = (a-1)*low-1;
    for (const L of witnesses) byResidue[L%a] = bound;
    result.push(gapLimits(a,byResidue));
  }
  return result;
}

// Factor the interval once. A remaining prime factor larger than the largest
// permitted anchor cannot divide a candidate anchor count x.
function divisorsAtMost(low, high, maximum) {
  const rows = Array.from({length:high-low+1}, () => [1]);
  for (let p=2; p<=maximum; p++) if (isPrime(p)) {
    for (let L=Math.ceil(low/p)*p; L<=high; L+=p) {
      const values=rows[L-low], oldLength=values.length;
      for (let power=p; power<=maximum && L%power===0; power*=p) {
        for (let j=0; j<oldLength; j++) {
          const x=values[j]*power;
          if (x<=maximum) values.push(x);
        }
      }
    }
  }
  for (const values of rows) values.sort((x,y)=>x-y);
  return rows;
}

function largestAtMost(values, bound) {
  let start=0, end=values.length;
  while (start+1<end) {
    const middle=Math.floor((start+end)/2);
    if (values[middle]<=bound) start=middle;
    else end=middle;
  }
  return values[start];
}

function divisorLimits(ratio, end, z, multiplier) {
  const step=end-z-2, first=Math.max(2,Math.floor(ratio/2));
  const last=Math.min(multiplier*ratio,Math.floor((end-3)/(step+1)));
  requireTrue(step>=1 && last>=first, "sharp interval bounds");
  const firstQ=previousPrime(Math.floor((end-3)/(first+1)));
  const bottom=end-firstQ-2;
  const lists=divisorsAtMost(bottom,z,last);
  const result=[];
  for (let a=first; a<=last; a++) {
    const q=previousPrime(Math.floor((end-3)/(a+1)));
    const low=end-q-2;
    if (low>z || a*q>=low) continue;
    requireTrue(isPrime(q) && low>=bottom && q>=2, "sharp field order");
    const byResidue=new Float64Array(a);
    for (let L=z; L>=low; L--) {
      const d=largestAtMost(lists[L-bottom],a);
      const cap=Math.min(a*q*q-L,Math.floor((a*L-1)/d)-L);
      if (cap<=byResidue[L%a]) continue;
      requireTrue(d*(L+cap)<a*L && L+cap<=a*q*q, "cut and plane inequalities");
      byResidue[L%a]=cap;
    }
    result.push(gapLimits(a,byResidue));
  }
  return result;
}

function coverBand(sets, low, high, totals) {
  const first=Math.floor(low/3)+1, last=Math.floor(high/3);
  if (first>last) return;
  const pool=[];
  for (const s of sets) {
    if (s.maximum<=low) continue;
    const missing=[];
    for (let h=0; h<s.a; h++) if (s.caps[h]<high) missing.push(h);
    pool.push({...s,missing});
  }
  pool.sort((x,y)=>x.missing.length*y.a-y.missing.length*x.a || x.a-y.a);
  let product=1;
  for (const s of pool) {
    if (!s.prime || s.missing.length!==1 || s.missing[0]!==0) continue;
    if (product>Math.floor(last/s.a)) {totals.productBands++;return;}
    product*=s.a;
  }
  const basis=pool.filter(s=>s.prime).slice(0,3);
  function check(h) {
    totals.testedGaps++;
    const g=3*h;
    for (const s of pool) if (s.caps[h%s.a]>=g) return;
    throw new Error("uncovered gap "+g);
  }
  if (basis.length<3) {
    totals.directBands++;
    for (let h=first; h<=last; h++) check(h);
    return;
  }
  totals.crtBands++;
  const M=basis.reduce((v,s)=>v*s.a,1);
  const weights=basis.map(s=>(M/s.a)*inverse((M/s.a)%s.a,s.a));
  requireTrue(3*Math.max(...basis.map(s=>s.a))*M<Number.MAX_SAFE_INTEGER,"exact CRT");
  for (const x of basis[0].missing) for (const y of basis[1].missing) {
    const partial=x*weights[0]+y*weights[1];
    for (const z of basis[2].missing) {
      const r=(partial+z*weights[2])%M;
      for (let h=r+Math.floor((last-r)/M)*M; h>=first; h-=M) check(h);
    }
  }
}

export function verifyEnvelope(csv, options = {}) {
  const selectedRatios = options.ratios ?? ratios;
  const previousAllTargetThreshold = options.previousAllTargetThreshold ?? top + 1;
  requireTrue(Number.isSafeInteger(previousAllTargetThreshold) && previousAllTargetThreshold > 2, "upper threshold");
  requireTrue(Array.isArray(selectedRatios) && selectedRatios.length > 0 &&
    selectedRatios.every((value, i) => Number.isSafeInteger(value) && value > 1 &&
      (i === 0 || value < selectedRatios[i - 1])), "descending integer ratios");
  const lines=csv.trimEnd().split("\n");
  requireTrue(lines.shift()==="ratio,upper,field,lastWitness,method,parameter","CSV header");
  const certificate=lines.map(line=>line.split(","));
  let higherLower=previousAllTargetThreshold, rowIndex=0;
  const reports=[];
  for (const ratio of selectedRatios) {
    const totals={ratio,rows:0,roughRows:0,divisorRows:0,productBands:0,crtBands:0,
      directBands:0,testedGaps:0};
    let expected;
    while (rowIndex<certificate.length && Number(certificate[rowIndex][0])===ratio) {
      const [k,e0,q0,z0,method,a0]=certificate[rowIndex++];
      const [end,q,z,parameter]=[e0,q0,z0,a0].map(Number);
      requireTrue([end,q,z,parameter].every(Number.isSafeInteger),"integer row");
      if (!totals.rows) {
        totals.upper=end;
        requireTrue(end<previousAllTargetThreshold && end+1>=higherLower,"overlap with preceding ratio");
      } else requireTrue(end===expected,"nonconsecutive intervals within a ratio");
      requireTrue(0<z && z+2<=end && parameter>0 && parameter<=2000,"row bounds");
      const high=(ratio-1)*end;
      let low, width, sets;
      if (method==="rough") {
        sets=roughLimits(ratio,end,q,z,parameter);
        low=0;
        width=Math.ceil((ratio-1)/12)*end;
        totals.roughRows++;
      } else {
        requireTrue(method==="divisor" && q===0 && parameter===4,"sharp row type");
        sets=divisorLimits(ratio,end,z,parameter);
        low=19*(z+2);
        width=Math.ceil((high-low)/12);
        totals.divisorRows++;
      }
      for (let x=low; x<high; x+=width) coverBand(sets,x,Math.min(x+width,high),totals);
      expected=z+1;
      totals.rows++;
    }
    requireTrue(totals.rows>0,"missing ratio");
    higherLower=expected+1;
    totals.lower=higherLower;
    reports.push(totals);
  }
  requireTrue(rowIndex===certificate.length,"trailing unidentified rows");
  return {previousAllTargetThreshold,endpointSHA256:createHash("sha256").update(csv).digest("hex"),reports};
}

if (typeof process!=="undefined" && process.argv[1] &&
    import.meta.url===new URL(process.argv[1],"file://").href) {
  const csv=readFileSync(new URL("./ratio-envelope.csv",import.meta.url),"utf8");
  console.log(JSON.stringify(verifyEnvelope(csv),null,2));
}
