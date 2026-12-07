// Moving-front certificate for the canonical period-two western half.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const width=19,mask=2**width-1, ether=[64,97,50,95];
function hitAfter(s,t){
  for(let n=0;n<width;n++){
    const wall=(t+n)%2;
    if(wall && !(s&1))return n;
    s=((s>>>1)^(s|(s<<1)|wall))&mask;
  }
  throw Error("Missing forced-half hit from the joined front");
}
function movingStep(s,t){
  const left=(ether[t%4]>>(t%7))&1, right=(ether[t%4]>>((t+1)%7))&1;
  return (s^((s<<1)|left|(s<<2)|(left<<1)|right))&mask;
}
function cellsStep(s,t){
  const read=(i)=>i<0?((ether[t%4]>>((t-1-i)%7))&1):Math.floor(s/2**i)%2;
  let out=0;
  for(let j=0;j<width;j++)if(read(j)!==Number(Boolean(read(j-1)||read(j-2))))out+=2**j;
  return out;
}
export function catalogue(){
  let s=0;const entries=[];
  for(let t=0;t<7168;t++){
    if(t%7===0)entries.push(s+2**width*hitAfter(s,t));
    const next=movingStep(s,t);
    if(next!==cellsStep(s,t))throw Error("Scalar front mismatch at "+t);
    s=next;
    if((t+1)%28===0 && s===0 && t+1!==7168)throw Error("Early complete return");
  }
  if(s!==0||entries.length!==1024)throw Error("Invalid cycle");
  return entries;
}
function direct(q){
  let x=0n;
  for(let k=0;k<q;k++)x|=1n<<BigInt(7*k);
  for(let t=0;t<=7*q+17;t++){
    const w=BigInt(t%2);
    if(w && !(x&1n))return t;
    x=(x>>1n)^(x|(x<<1n)|w);
  }
  throw Error("Physical first hit missed");
}
function audit(){
  const entries=catalogue(),delta=entries.map(s=>Math.floor(s/2**width));
  const matches=[];let directUpdates=0;
  const samples=[...Array(2048).keys(),2050,2122,2250,2634,4096,4298,4682];
  for(const q of samples){const t=direct(q);if(t!==7*q+delta[q%1024])throw Error("Independent western row disagreement");
    directUpdates+=t; if(q<8||q>=2048)matches.push({particles:q,first_hit:t});}
  if(delta.every((v,i)=>v===delta[(i+512)%1024]))throw Error("Nonminimal period");
  const distribution={};for(const h of delta)distribution[h]=(distribution[h]??0)+1;
  const b=Buffer.alloc(3*entries.length);
  entries.forEach((v,i)=>b.writeUIntLE(v,3*i,3));
  return {clock:"black exactly at odd ticks",western_black_sites:"0,7,...,7(q-1)",width,cycle_ticks:7168,
    sharp_delay_period:1024,delays:distribution,maximal_delay:Math.max(...delta),sharp_residues:delta.flatMap((h,i)=>h===17?[i]:[]),
    encoded_cycle_sha256:createHash("sha256").update(b).digest("hex"),scalar_front_bits:7168*width,
    independently_driven_physical_rows:samples.length,direct_row_updates:directUpdates,samples:matches};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const text=JSON.stringify(audit(),null,2)+"\n";
  if(process.argv[2]){if(readFileSync(process.argv[2],"utf8").replaceAll("\r\n","\n")!==text)throw Error("Receipt differs");}
  else process.stdout.write(text);
}
