/** Independently verify the extremal frontiers of the full availability diagram. */
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {scope19} from "./exact-right.mjs";

function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return (((x+(x>>>4))&0xf0f0f0f)*0x1010101)>>>24;}
function independentlyPossible(nearMasks){
 const tails=Array.from({length:24},()=>[]), goodU=new Uint8Array(1<<22);
 function safe(i,n){for(let d=1;3*d<n;d++)if((i & (i>>d) & (i>>(2*d)) & (i>>(3*d)))!==0)return false;return true;}
 for(let y=0;y<1<<23;y++)if(safe(y,23))tails[pop(y)].push(y);
 const crossings=[];for(let start=0;start<22;start++)for(let step=1;start+3*step<45;step++){if(start+3*step<22)continue;let u=0,v=0;for(let k=0;k<4;k++){const j=start+k*step;if(j<22)u|=1<<j;else v|=1<<(j-22);}crossings.push([u,v]);}
 function filters(k){
  const pool=tails[19-k],sets=new Map(),blocks=Math.ceil(pool.length/32);
  function avoids(mask){if(sets.has(mask))return sets.get(mask);const bits=new Uint32Array(blocks);for(let j=0;j<pool.length;j++)if((pool[j]&mask)!==mask)bits[j>>5]|=1<<(j&31);sets.set(mask,bits);return bits;}
  function extendsNear(A){if(!safe(A,22))return false;const forbidden=new Set();for(const [u,v] of crossings)if((u&A)===u)forbidden.add(v);
   if(!forbidden.size)return pool.length>0;const ordered=[...forbidden].sort((a,b)=>pop(a)-pop(b)),slices=ordered.map(avoids);
   for(let off=0;off<blocks;off++){let possible=slices[0][off];for(let i=1;possible&&i<slices.length;i++)possible&=slices[i][off];if(possible)return true;}return false;
  }return extendsNear;
 }
 const actual=new Set(nearMasks),requires=new Set(actual);
 for(const m of nearMasks){let sub=m;while(sub){if(pop(sub)>=5)requires.add(sub);sub=(sub-1)&m;}}
 const groups=Array.from({length:16},()=>[]);for(const a of requires)groups[pop(a)].push(a);
 const totals={};for(let k=5;k<groups.length;k++){const extensions=filters(k);let inherited=0,computed=0,local=0;for(const A of groups[k]){
  let v=A,yes=false;while(v){const b=v&-v;v^=b;if(goodU[A^b]){yes=true;inherited++;break;}}
  if(!yes){computed++;yes=extensions(A);if(yes)local++;}if(yes)goodU[A]=1;
 }totals[k]={group:groups[k].length,inherited,computed,local};}
 return {lookup:goodU,stars:totals};
}

const report=JSON.parse(readFileSync(new URL("./right19-world.json",import.meta.url),"utf8"));
const bytes=readFileSync(new URL("./right19.bdd",import.meta.url));
if (createHash("sha256").update(bytes).digest("hex")!==report.sha256)throw Error("Input hash");
let index=0;
function read() {
  let value=0,shift=0;
  for(;;){
    if(index>=bytes.length || shift>28)throw Error("Malformed index");
    const v=bytes[index++];
    value+=(v%128)*2**shift;
    if(v<128)return value;
    shift+=7;
  }
}
const nodes=[];
for(let site=0;site<22;site++){
  for(let j=0;j<report.bdd_layers[site];j++){
    const no=read(),yes=read();
    if(no===yes || no>=nodes.length+2 || yes>=nodes.length+2)throw Error("Invalid decision diagram");
    nodes.push([site,no,yes]);
  }
}
if(index!==bytes.length || report.root!==nodes.length+1)throw Error("Inconsistent diagram");
const oracle=scope19(),truth=new Uint8Array(1<<22),maximal=[];
for(let a=0;a<truth.length;a++)oracle.exists(a);
for(const [a,b] of oracle.minimal){
  const word=BigInt(a)|(BigInt(b)<<22n);
  if(word.toString(2).replace(/0/g,"").length!==19)throw Error("Positive witness has the wrong size");
  for(let d=1n;3n*d<45n;d++)if(word&(word>>d)&(word>>(2n*d))&(word>>(3n*d)))throw Error("Positive witness contains a progression");
  truth[a]=1;
}
for(let j=0;j<22;j++){
  const bit=1<<j;
  for(let start=0;start<truth.length;start+=2*bit)for(let a=start+bit;a<start+2*bit;a++)truth[a]|=truth[a-bit];
}
let negatives=0;
for(let a=0;a<truth.length;a++){
  let id=report.root;
  while(id>=2){const [site,no,yes]=nodes[id-2];id=(a&(1<<site))?yes:no;}
  if(id!==truth[a])throw Error("Positive closure differs from the diagram");
  if(!id){
    negatives++;
    let last=true;
    for(let j=0;j<22;j++)if(!(a&(1<<j))&&!truth[a|(1<<j)]){last=false;break;}
    if(last)maximal.push(a);
  }
}
const independent=independentlyPossible(maximal);
for(const a of maximal)if(independent.lookup[a])throw Error("Impossible set admits a right completion");
console.log(JSON.stringify({states:truth.length,negatives,positive_witnesses:oracle.minimal.length,
  independently_checked_maximal_negatives:maximal.length}));
