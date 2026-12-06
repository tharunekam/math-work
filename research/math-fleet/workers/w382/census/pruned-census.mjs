import {createHash} from "node:crypto";
import {readFileSync, writeFileSync} from "node:fs";
function boundedCensus(n, want, caps, mode, output) {
  const power = Array.from({length:n}, (_,i)=>2**i);
  const bitsLow = Array.from({length:n}, (_,i)=>i<32 ? 1<<i : 0);
  const bitsHigh = Array.from({length:n}, (_,i)=>i>=32 ? 1<<(i-32) : 0);
  const futureLow = Array.from({length:n+1}, (_,i)=>i<32 ? ((0xffffffff<<i) >>> 0) : 0);
  const highWidth = Math.max(0,n-32);
  const allHigh = (1<<highWidth)-1;
  const futureHigh = Array.from({length:n+1}, (_,i)=>i<=32 ? allHigh : (allHigh & (0xffffffff<<(i-32))));
  if (n<32) {
    const allLow = (1<<n)-1;
    for(let i=0;i<=n;i++) futureLow[i] &= allLow;
  }
  const pairs = Array.from({length:n}, (_,depth)=>{
    const rows=[];
    for(let step=1;2*step<=depth && depth+step<n;step++){
      const x=depth-step,y=depth-2*step,end=depth+step;
      rows.push([(x<32?1<<x:0)|(y<32?1<<y:0),
        (x>=32?1<<(x-32):0)|(y>=32?1<<(y-32):0),
        end<32?1<<end:0,end>=32?1<<(end-32):0]);
    }
    return rows;
  });
  function popcount(x) {
    x -= (x>>>1)&0x55555555;
    x = (x&0x33333333)+((x>>>2)&0x33333333);
    x = (x+(x>>>4))&0x0f0f0f0f;
    return (x*0x01010101)>>>24;
  }
  let nodes=0,solutions=0,capacityPrunes=0,availabilityPrunes=0,spanPrunes=0;
  function visit(i,need,lo,hi,denyLo,denyHi,mask){
    nodes++;
    if(need===0){solutions++;if(output)output(mask);return;}
    if(i===n || (i>0 && caps[n-i]<need)){capacityPrunes++;return;}
    const availableLow=futureLow[i]&~denyLo;
    const availableHigh=futureHigh[i]&~denyHi;
    if(mode>=1 && popcount(availableLow)+popcount(availableHigh)<need){availabilityPrunes++;return;}
    if(mode>=2){
      const first=availableLow ? 31-Math.clz32((availableLow&-availableLow)>>>0)
        : 63-Math.clz32((availableHigh&-availableHigh)>>>0);
      const last=availableHigh ? 63-Math.clz32(availableHigh) : 31-Math.clz32(availableLow);
      if(last-first+1<n && caps[last-first+1]<need){spanPrunes++;return;}
      i=first;
    }
    visit(i+1,need,lo,hi,denyLo,denyHi,mask);
    if((denyLo&bitsLow[i])||(denyHi&bitsHigh[i]))return;
    let nextLow=denyLo,nextHigh=denyHi;
    for(const row of pairs[i]){
      if((lo&row[0])===row[0]&&(hi&row[1])===row[1]){
        nextLow|=row[2];nextHigh|=row[3];
      }
    }
    visit(i+1,need-1,lo|bitsLow[i],hi|bitsHigh[i],nextLow,nextHigh,mask+power[n-1-i]);
  }
  visit(0,want,0,0,0,0,0);
  return {n,want,mode,nodes,solutions,capacityPrunes,availabilityPrunes,spanPrunes};
}

const [populationText, output, modeText = "2"] = process.argv.slice(2);
const population = Number(populationText);
const mode = Number(modeText);
if (![21, 22].includes(population) || !output || ![0, 1, 2].includes(mode)) {
  throw Error("usage: node pruned-census.mjs POPULATION OUTPUT [MODE]");
}
const capacities = JSON.parse(readFileSync(new URL("maxima-through-45.json", import.meta.url))).caps;
const expected = {
  21: [8281508, "f0b861b586df0e271086aed0f92bb4b5bd34e02949e756e36405c21ae0223087"],
  22: [265779, "cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0"],
};
const hash = createHash("sha256");
const bytes = Buffer.alloc(8);
let previous = -1;
const result = boundedCensus(45, population, capacities, mode, mask => {
  if (mask <= previous) throw Error("nonincreasing catalogue");
  previous = mask;
  bytes.writeBigUInt64LE(BigInt(mask));
  hash.update(bytes);
});
result.binary_sha256 = hash.digest("hex");
if (result.solutions !== expected[population][0] || result.binary_sha256 !== expected[population][1]) {
  throw Error("independent original catalogue digest mismatch");
}
result.ordinary_kernel_verified = false;
writeFileSync(output, JSON.stringify(result, null, 2) + "\n");
console.log(JSON.stringify(result));
