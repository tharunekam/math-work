/** Independently verify the extremal frontiers of the full availability diagram. */
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {scope19} from "./exact-right.mjs";

import {independentlyPossible} from "./right-tail-lookup.mjs";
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
