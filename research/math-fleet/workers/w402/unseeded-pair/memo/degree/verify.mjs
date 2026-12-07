import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";

const source=readFileSync(new URL("./PackedDegrees.lean",import.meta.url),"utf8");
const literal=source.match(/def byteCount[\s\S]*?\(0x([0-9a-f]+) >>>/);
if(!literal)throw Error("byte-count literal is missing");
const table=BigInt("0x"+literal[1]);
const byte=Uint8Array.from({length:256},(_,v)=>Number((table>>BigInt(4*v))&15n));
let bitTotal=0;
for(let value=0;value<2**24;value++) {
  const fromTable=byte[value&255]+byte[(value>>>8)&255]+byte[(value>>>16)&255];
  let row=value, ordinary=0;
  while(row!==0){row&=row-1;ordinary++;}
  if(ordinary!==fromTable)throw Error("population count differs at "+value);
  bitTotal+=ordinary;
}
if(bitTotal!==24*2**23)throw Error("wrong aggregate one-bit census");
console.log(JSON.stringify({rows:2**24,one_bits:bitTotal,
  source_sha256:createHash("sha256").update(source).digest("hex")}));
