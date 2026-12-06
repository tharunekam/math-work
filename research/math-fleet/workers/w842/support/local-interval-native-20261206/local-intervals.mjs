import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";

const upper = 6_310_712_125;
const bands = [
  {ratio:626, lower:56_063_259, moduli:[631,641,643,647,653]},
  {ratio:800, lower:83_354_349, moduli:[809,811,821,823,827]},
];

function insist(condition,message) {
  if (!condition) throw new Error(message);
}

function isPrime(value) {
  if (!Number.isSafeInteger(value) || value<2) return false;
  for (let d=2; d*d<=value; d++) if (value%d===0) return false;
  return true;
}

function smallPrimes(limit) {
  return Array.from({length:limit+1},(_,i)=>i).filter(isPrime);
}

function freshWitnesses(moduli) {
  return moduli.map(a=>new Int32Array(a).fill(-1));
}

function hashWitnesses(hash,witnesses) {
  for (const row of witnesses) {
    const bytes=new Uint8Array(4*(row.length-1));
    const view=new DataView(bytes.buffer);
    for (let residue=1; residue<row.length; residue++) {
      insist(row[residue]>=0,"missing reduced residue");
      view.setUint32(4*(residue-1),row[residue],true);
    }
    hash.update(bytes);
  }
}

// Search odd integers forward. Each recorded offset is the least rough witness
// of that residue in the current slab and is therefore uniquely reproducible.
function buildSlab(end,moduli,oddPrimes) {
  const largest=moduli.at(-1);
  let q=Math.floor((end-3)/(largest+1));
  while (q>=2 && !isPrime(q)) q--;
  const low=end-q-2, last=end-2;
  const witnesses=freshWitnesses(moduli);
  let missing=moduli.reduce((sum,a)=>sum+a-1,0), candidates=0;
  const segmentSize=32768;
  const firstOdd=low%2===1 ? low : low+1;
  for (let first=firstOdd; first<=last; first+=2*segmentSize) {
    const size=Math.min(segmentSize,Math.floor((last-first)/2)+1);
    const rough=new Uint8Array(size).fill(1);
    for (const p of oddPrimes) {
      let distance=(p-first%p)%p;
      if (distance%2) distance+=p;
      for (let j=distance/2; j<size; j+=p) rough[j]=0;
    }
    for (let i=0; i<size; i++) {
      if (!rough[i]) continue;
      candidates++;
      const L=first+2*i;
      for (let j=0; j<moduli.length; j++) {
        const residue=L%moduli[j];
        insist(residue>0,"candidate divisible by a modulus");
        if (witnesses[j][residue]<0) {
          witnesses[j][residue]=L-low;
          missing--;
        }
      }
      if (missing===0) return {end,q,lastWitness:L,candidates,witnesses};
    }
  }
  throw new Error("Unfilled generated slab ending at "+end);
}

function checkMargins(end,q,lastWitness,band) {
  const low=end-q-2, firstTarget=lastWitness+2;
  const least=band.moduli[0], greatest=band.moduli.at(-1);
  insist(isPrime(q) && low>greatest && greatest*q<low, "field separation");
  insist(q*q>=end && (least-1)*low>(band.ratio-1)*end, "class capacity");
  insist(firstTarget<=end && lastWitness>=low, "empty interval");
  return low;
}

function checkModuli(band) {
  const {moduli,ratio}=band;
  insist(moduli.every((p,i)=>isPrime(p)&&p>ratio&&(!i||moduli[i-1]<p)), "moduli");
  const product=moduli.reduce((v,p)=>v*BigInt(p),1n);
  insist(product>BigInt(ratio-1)*BigInt(upper),"gap may be divisible by every modulus");
  return product;
}

export function generateEndpoints() {
  const endpoints=[], reports=[];
  for (const band of bands) {
    const product=checkModuli(band);
    const oddPrimes=smallPrimes(band.moduli.at(-1)).filter(p=>p!==2);
    let end=upper, count=0, candidates=0, largestWitnessSpan=0;
    const hash=createHash("sha256");
    while (end>=band.lower) {
      const row=buildSlab(end,band.moduli,oddPrimes);
      const low=checkMargins(end,row.q,row.lastWitness,band);
      endpoints.push([band.ratio,end,row.q,row.lastWitness].join(","));
      hashWitnesses(hash,row.witnesses);
      largestWitnessSpan=Math.max(largestWitnessSpan,row.lastWitness-low+1);
      candidates+=row.candidates;
      count++;
      end=row.lastWitness+1;
    }
    insist(end===band.lower-1,"lower endpoint");
    reports.push({ratio:band.ratio,lower:band.lower,upper,moduli:band.moduli,
      product:String(product),slabs:count,largestWitnessSpan,candidates,
      canonicalWitnesses:count*band.moduli.reduce((v,a)=>v+a-1,0),witnessSHA256:hash.digest("hex")});
  }
  return {csv:"ratio,upper,q,lastWitness\n"+endpoints.join("\n")+"\n",reports};
}

// Independently reconstruct full integer intervals, including even numbers.
// Traversing backward and overwriting finds the first witness of each residue.
export function verifyEndpoints(csv) {
  const lines=csv.trimEnd().split("\n");
  insist(lines.shift()==="ratio,upper,q,lastWitness","CSV header");
  let index=0;
  const results=[];
  for (const band of bands) {
    checkModuli(band);
    const primes=smallPrimes(band.moduli.at(-1));
    const hash=createHash("sha256");
    let expected=upper, count=0, candidates=0, largestWitnessSpan=0;
    while (index<lines.length) {
      const [ratio,end,q,last]=lines[index].split(",").map(Number);
      if (ratio!==band.ratio) break;
      index++;
      insist([ratio,end,q,last].every(Number.isSafeInteger),"CSV integers");
      insist(end===expected,"uncovered or overlapping adjacent intervals");
      const low=checkMargins(end,q,last,band), width=last-low+1;
      const composite=new Uint8Array(width);
      for (const p of primes) {
        const start=Math.ceil(low/p)*p-low;
        for (let offset=start; offset<width; offset+=p) composite[offset]=1;
      }
      const witnesses=freshWitnesses(band.moduli);
      for (let offset=width-1; offset>=0; offset--) {
        if (composite[offset]) continue;
        candidates++;
        const L=low+offset;
        band.moduli.forEach((a,j)=>{
          const residue=L%a;
          insist(residue!==0,"independent roughness");
          witnesses[j][residue]=offset;
        });
      }
      hashWitnesses(hash,witnesses);
      const maxFirst=witnesses.reduce((m,row)=>Math.max(m,...row),-1);
      insist(maxFirst===width-1,"last witness is not the completion boundary");
      expected=last+1;
      largestWitnessSpan=Math.max(largestWitnessSpan,width);
      count++;
    }
    insist(expected===band.lower-1,"independent lower target");
    results.push({ratio:band.ratio,lower:expected+1,slabs:count,
      largestWitnessSpan,candidates,witnessSHA256:hash.digest("hex")});
  }
  insist(index===lines.length,"unmatched endpoint rows");
  return results;
}

export function verifyLocalIntervals(csv) {
  const generated=generateEndpoints();
  insist(generated.csv===csv,"changed endpoint certificate");
  const independent=verifyEndpoints(csv);
  for (const [i,row] of independent.entries()) {
    for (const key of Object.keys(row)) insist(row[key]===generated.reports[i][key],"audit mismatch: "+key);
  }
  return {upper,endpointSHA256:createHash("sha256").update(csv).digest("hex"),
    byteLength:csv.length,reportedBands:generated.reports,independent};
}

if (typeof process!=="undefined" && process.argv[1] &&
    import.meta.url===new URL(process.argv[1],"file://").href) {
  const path=new URL("./local-intervals.csv",import.meta.url);
  console.log(JSON.stringify(verifyLocalIntervals(readFileSync(path,"utf8")),null,2));
}
