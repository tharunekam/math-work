import fs from "node:fs/promises";
import path from "node:path";
import { createHash } from "node:crypto";
import { inflateSync } from "node:zlib";
import { prepareNativeGeometry } from "./native-prefix-membership.mjs";
import { checkRequiredMark } from "./native-prefix-projection.mjs";

const [cachedir, outfile, ...coordinates] = process.argv.slice(2);
if(!cachedir||!outfile||coordinates.length<2||coordinates.length%2)throw Error("Usage: node run-native-prefix.mjs CACHE OUTPUT.json mark id [mark id ...]");
const prefix=[];
for(let i=0;i<coordinates.length;i+=2){const m=Number(coordinates[i]),id=Number(coordinates[i+1]);
 if(!Number.isInteger(m)||m<0||m>=36||m===7||!Number.isInteger(id)||id<=0||id>=8192||prefix.some(x=>x[0]===m))throw Error("invalid distinct native marks or IDs");
 prefix.push([m,id]);}
if(prefix[0][0]!==19)throw Error("This worker owns the support-19 partition below 7#1352.");
if(!Uint8Array.fromBase64)Uint8Array.fromBase64=s=>new Uint8Array(Buffer.from(s,"base64"));
const manifest=JSON.parse(await fs.readFile(new URL("native-prefix-inputs.json",import.meta.url),"utf8"));
async function get([relative,commit]){
 if(!/^[0-9a-f]{40}$/.test(commit)||!relative.startsWith("research/lefttosolve/mo-460505/w102/")||relative.split("/").includes(".."))throw Error("unsafe input path");
 const file=path.resolve(cachedir,commit,relative);
 try{const content=await fs.readFile(file,"utf8");return JSON.parse(content);}catch(e){if(e.code!=="ENOENT")throw e;}
 const response=await fetch("https://raw.githubusercontent.com/tharunekam/math-work/"+commit+"/"+relative);
 if(!response.ok)throw Error("cannot fetch "+commit+"/"+relative+": "+response.status);
 const s=await response.text(),d=JSON.parse(s);await fs.mkdir(path.dirname(file),{recursive:true});await fs.writeFile(file,s);return d;
}
const p=manifest.physics;
const [bank,domains,classes,delta,overlay,catalogue]=await Promise.all([p.bank,p.domains,p.classes,p.delta,p.overlay,p.catalogue].map(get));
const physical=await Promise.all(p.physical.map(get));
const basedir=p.classes[0].slice(0,p.classes[0].lastIndexOf("/")+1);
const shards=await Promise.all(classes.shards.map(async item=>{const o=await get([basedir+item.file,item.commit]);return Object.entries(o).find(([k])=>k.includes("base64"))[1];}));
function unzip(b,len){const x=new Uint8Array(inflateSync(Buffer.from(b,"base64")));if(x.length!==len)throw Error("length mismatch");return x;}
const hash=b=>createHash("sha256").update(b).digest("hex"),raw=new Uint8Array(597872);
for(const s of await Promise.all(p.masks.map(get))){const a=unzip(s.bitmask_zlib_base64,raw.length);if(hash(a)!==s.bitmask_sha256)throw Error("signed source check");for(let i=0;i<raw.length;i++)raw[i]|=a[i];}
if(hash(raw)!==manifest.hashes.negative)throw Error("conditional mask digest");
const g=prepareNativeGeometry({bank,domains,classes,delta,overlay,catalogue:catalogue.catalogue,physical,shards},unzip,hash);
const r=checkRequiredMark(g,prefix,raw);
const choice=r.contradiction?r:r.indices_complete?r:r.proofs[0];
await fs.writeFile(outfile,JSON.stringify(choice)+"\n",{flag:"wx"});
console.log(JSON.stringify({prefix,terminal:choice.contradiction?.terminal,required:choice.required,remaining:choice.remaining,indices_complete:choice.indices_complete}));
