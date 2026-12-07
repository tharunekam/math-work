"use strict";
const fs=require("node:fs"),crypto=require("node:crypto");
const original=fs.readFileSync(process.argv[2]);
if(crypto.createHash("sha256").update(original).digest("hex")!=="6fabe5e3da35ec3b96fb4319008e141110b29b1317ee40448bf03a454aa6842f")throw Error("incorrect original proof");
const s=original.toString("utf8"),b=s.slice(s.indexOf("noncomputable def B :"),s.indexOf("private theorem B_eq"));
const chunks=Array.from(b.matchAll(/0x[0-9a-f]+/g),m=>BigInt(m[0]));
if(chunks.length!==123)throw Error("incorrect limb framing");
let B=0n;for(let i=chunks.length-1;i>=0;i--)B=(B<<8192n)|chunks[i];
const rec=JSON.parse(fs.readFileSync(process.argv[3],"utf8")),zs=rec.selected;
if(zs.length!==996||!zs.every((z,i)=>Number.isSafeInteger(z)&&z>=1&&z<=1413&&(!i||zs[i-1]<z)))throw Error("bad triangular indices");
const full=(1n<<1000001n)-1n,mandatory=full^3n;
let twice=mandatory;
for(const n of [2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285,3,5,480])twice&=~(1n<<BigInt(n));
let one=0n,two=0n;
for(const z of zs){const f=(B<<BigInt(z*(z+1)/2))&full;two|=one&f;one|=f;}
if((one&mandatory)!==mandatory||(two&twice)!==twice)throw Error("missing integer");
console.log(JSON.stringify({eligible_inputs:999999,number_of_indices:zs.length,maximum:zs.at(-1),all_required_single_and_double_bits:true}));
