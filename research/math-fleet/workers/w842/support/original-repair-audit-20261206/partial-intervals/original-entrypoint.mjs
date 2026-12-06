import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";

const ratio=626, largestModulus=709, firstUpper=56_063_258;

function requireTrue(ok,message) {
  if (!ok) throw new Error(message);
}

function prime(n) {
  if (!Number.isSafeInteger(n)||n<2) return false;
  for (let d=2; d*d<=n; d++) if (n%d===0) return false;
  return true;
}

const primes=Array.from({length:largestModulus+1},(_,i)=>i).filter(prime);
const primeSet=new Set(primes);
const moduli=Array.from({length:largestModulus-1},(_,i)=>i+2)
  .filter(a=>a%3!==0&&(primeSet.has(a)||a>=ratio-60));

function inverse(n,p) {
  let oldRem=n,rem=p,oldCoeff=1,coeff=0;
  while (rem) {
    const quotient=Math.floor(oldRem/rem);
    [oldRem,rem]=[rem,oldRem-quotient*rem];
    [oldCoeff,coeff]=[coeff,oldCoeff-quotient*coeff];
  }
  requireTrue(oldRem===1,"noncoprime CRT basis");
  return (oldCoeff%p+p)%p;
}

function checkSlab(end,q,z) {
  const low=end-q-2;
  requireTrue(prime(q) && largestModulus*q<low && end<=q*q,"field margin");
  requireTrue(low>largestModulus && low<=z && z+2<=end,"nonempty slab");
  return low;
}

function masksFromSlab(low,z,independent) {
  const width=z-low+1;
  const selected=moduli.map(a=>new Uint8Array(a));
  if (!independent) {
    const rough=new Uint8Array(width).fill(1);
    for (const p of primes) {
      const first=(p-low%p)%p;
      for (let j=first; j<width; j+=p) rough[j]=0;
    }
    for (let i=0; i<width; i++) if (rough[i]) {
      const value=low+i;
      for (let j=0; j<moduli.length; j++) selected[j][value%moduli[j]]=1;
    }
  } else {
    // Work downward on odd numbers and strike from the largest multiple in range.
    const top=z%2===1?z:z-1;
    const oddCount=Math.floor((top-low)/2)+1;
    const composite=new Uint8Array(oddCount);
    for (const p of primes) {
      if (p===2) continue;
      let last=Math.floor(top/p)*p;
      if (last%2===0) last-=p;
      for (let j=(top-last)/2; j<oddCount; j+=p) composite[j]=1;
    }
    for (let i=0; i<oddCount; i++) if (!composite[i]) {
      const value=top-2*i;
      for (let j=0; j<moduli.length; j++) selected[j][value%moduli[j]]=1;
    }
  }
  return moduli.map((a,j)=>{
    const present=new Uint8Array(a), bad=[];
    for (let h=0; h<a; h++) {
      present[h]=selected[j][(a-(3*h)%a)%a];
      if (!present[h]) bad.push(h);
    }
    return {a,present,bad,prime:primeSet.has(a)};
  });
}

function digestMasks(hash,sets) {
  for (const {a,present} of sets) {
    const packed=new Uint8Array(Math.ceil(a/8));
    for (let h=0;h<a;h++) packed[h>>3] |= present[h] << (h&7);
    hash.update(packed);
  }
}

function eligibleBasis(sets,low,gHigh) {
  const eligible=sets.filter(s=>(s.a-1)*low>gHigh)
    .sort((x,y)=>x.bad.length*y.a-y.bad.length*x.a || x.a-y.a);
  const basis=eligible.filter(s=>s.prime).slice(0,3);
  requireTrue(basis.length===3,"three eligible prime moduli");
  return {eligible,basis,other:eligible.filter(s=>!basis.includes(s))};
}

function noPossibleMultiple(eligible,upper) {
  let product=1;
  for (const s of eligible) if (s.prime && s.bad.length===1 && s.bad[0]===0) {
    if (product>Math.floor(upper/s.a)) return true;
    product*=s.a;
  }
  return false;
}

function checkRange(sets,low,gLow,gHigh,independent,totals) {
  const {eligible,basis,other}=eligibleBasis(sets,low,gHigh);
  const lower=Math.floor(gLow/3)+1,upper=Math.floor(gHigh/3);
  if (noPossibleMultiple(eligible,upper)) {
    totals.productRanges++;
    return;
  }
  totals.crtRanges++;
  const [A,B,C]=basis,AB=A.a*B.a,P=AB*C.a;
  const iB=inverse(A.a%B.a,B.a),iC=inverse(AB%C.a,C.a);
  // Independent closed-form CRT weights. Each idempotent is 1 in its own
  // prime modulus and 0 in the other two. Every integer operation is exact.
  const ea=B.a*C.a*inverse((B.a*C.a)%A.a,A.a);
  const eb=A.a*C.a*inverse((A.a*C.a)%B.a,B.a);
  const ec=AB*iC;
  requireTrue(3*largestModulus*P<Number.MAX_SAFE_INTEGER,"CRT exactness");
  for (const x of A.bad) for (const y of B.bad) {
    const xy=x+A.a*((((y-x)%B.a+B.a)%B.a)*iB%B.a);
    for (const z of C.bad) {
      let residue;
      if (independent) residue=(x*ea+y*eb+z*ec)%P;
      else residue=xy+AB*((((z-xy)%C.a+C.a)%C.a)*iC%C.a);
      const first=residue+Math.ceil((lower-residue)/P)*P;
      if (first>upper) continue;
      const last=first+Math.floor((upper-first)/P)*P;
      for (let h=independent?last:first; h>=first&&h<=last; h+=independent?-P:P) {
        totals.testedGaps++;
        let hit=false;
        for (const s of other) {
          if (s.present[h%s.a]) {hit=true;break;}
        }
        requireTrue(hit,"uncovered multiple of three: "+3*h);
      }
    }
  }
}

function checkBands(sets,low,end,independent,totals) {
  const bound=(ratio-1)*end;
  for (let gLow=0; gLow<bound; gLow+=25*end) {
    const gHigh=Math.min(gLow+25*end,bound);
    checkRange(sets,low,gLow,gHigh,independent,totals);
  }
}

function emptyTotals() {
  return {productRanges:0,crtRanges:0,testedGaps:0};
}

// Endpoint discovery is optional. Verification accepts only consecutive,
// explicitly listed intervals and reconstructs all arithmetic from their bounds.
export function generatePartialEndpoints(target=12_000_000) {
  const rows=["upper,q,lastWitness"];
  let end=firstUpper;
  while (end>=target) {
    let q=Math.floor((end-3)/(largestModulus+1));
    while (!prime(q)) q--;
    const low=end-q-2;
    let found=false;
    for (const percent of [80,86,92,97,100]) {
      const z=Math.min(end-2,low+Math.floor(q*percent/100));
      checkSlab(end,q,z);
      const sets=masksFromSlab(low,z,false);
      try {
        checkBands(sets,low,end,false,emptyTotals());
      } catch (error) {
        if (error.message.startsWith("uncovered multiple of three:")) continue;
        throw error;
      }
      rows.push([end,q,z].join(","));
      end=z+1;
      found=true;
      break;
    }
    if (!found) throw new Error("no certificate at target "+end);
  }
  return rows.join("\n")+"\n";
}

export function checkPartialCSV(csv,independent) {
  const lines=csv.trimEnd().split("\n");
  requireTrue(lines.shift()==="upper,q,lastWitness","CSV header");
  let expected=firstUpper, largest=0;
  const totals=emptyTotals();
  const digest=createHash("sha256");
  for (const line of lines) {
    const values=line.split(",").map(Number);
    requireTrue(values.length===3&&values.every(Number.isSafeInteger),"endpoint columns");
    const [end,q,z]=values;
    requireTrue(end===expected,"nonconsecutive target endpoints");
    const low=checkSlab(end,q,z),sets=masksFromSlab(low,z,independent);
    digestMasks(digest,sets);
    checkBands(sets,low,end,independent,totals);
    largest=Math.max(largest,z-low+1);
    expected=z+1;
  }
  return {firstUpper,lower:expected+1,slabs:lines.length,largestSpan:largest,
    moduli:moduli.length,...totals,maskSHA256:digest.digest("hex")};
}

export function verifyPartialCSV(csv) {
  const forward=checkPartialCSV(csv,false),backward=checkPartialCSV(csv,true);
  requireTrue(JSON.stringify(forward)===JSON.stringify(backward),"independent reconstruction");
  return {endpointSHA256:createHash("sha256").update(csv).digest("hex"),forward,backward};
}

if (typeof process!=="undefined" && process.argv[1] &&
    import.meta.url===new URL(process.argv[1],"file://").href) {
  const url=new URL("./partial-intervals.csv",import.meta.url);
  console.log(JSON.stringify(verifyPartialCSV(readFileSync(url,"utf8")),null,2));
}
