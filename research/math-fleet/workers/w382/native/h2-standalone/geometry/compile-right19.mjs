/** Compile the complete 22-bit availability predicate to an ordered binary decision diagram. */
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync} from "node:fs";
import {scope19} from "./exact-right.mjs";

const oracle=scope19(), size=1<<22;
let viable=0;
for (let mask=0;mask<size;mask++) if (oracle.exists(mask)) viable++;
let current=Uint32Array.from(oracle.cache,v=>Number(v===1));
const layers=[], bytes=[], rows=[];
let count=2;
function unsigned(value) {
  while(value>=128){bytes.push(value%128+128);value=Math.floor(value/128);}
  bytes.push(value);
}
for(let site=0;site<22;site++){
  const known=new Map(),next=new Uint32Array(current.length/2),prior=count;
  for(let i=0;i<next.length;i++){
    const no=current[2*i],yes=current[2*i+1];
    if(no===yes){next[i]=no;continue;}
    const key=no*size+yes;
    if(!known.has(key)){
      known.set(key,count++);
      rows.push([site,no,yes]);
      unsigned(no);
      unsigned(yes);
    }
    next[i]=known.get(key);
  }
  layers.push(count-prior);
  current=next;
}
const body=Buffer.from(bytes);
const path=new URL("./right19.bdd",import.meta.url);
if(process.argv[2]==="--write")writeFileSync(path,body);
else if(!body.equals(readFileSync(path)))throw Error("Stored decision diagram differs");
const sizes={};
for(const [first,last] of oracle.minimal){
  const board=BigInt(first)|(BigInt(last)<<22n);
  if(board.toString(2).replace(/0/g,"").length!==19)throw Error("Invalid positive witness weight");
  for(let d=1n;3n*d<45n;d++){
    if(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d)))throw Error("Positive witness contains a progression");
  }
  const weight=first.toString(2).replace(/0/g,"").length;
  sizes[weight]=(sizes[weight]??0)+1;
}
console.log(JSON.stringify({masks:size,viable,infeasible:size-viable,minimal:oracle.minimal.length,
  minimal_by_size:sizes,nodes:rows.length,root:current[0],layers,bytes:body.length,
  sha256:createHash("sha256").update(body).digest("hex")},null,2));
