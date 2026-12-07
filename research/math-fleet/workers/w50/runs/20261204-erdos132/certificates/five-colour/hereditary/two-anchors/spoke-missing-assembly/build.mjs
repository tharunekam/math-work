import {modules} from "./emit-support.mjs";
import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {resolve,join} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
const out=process.argv[2];
if(!out)throw Error("Usage: node build.mjs destination");
const digest=s=>createHash("sha256").update(s,"utf8").digest("hex");
const read=path=>readFileSync(fileURLToPath(new URL(path,import.meta.url)),"utf8");
const lock=JSON.parse(read("sources.json"));
const words=read("../compact-spoke-resultants/physical-words.json"), shapes=read("shapes.json");
if(digest(words)!==lock.bank||digest(shapes)!==lock.shapes)throw Error("source bank differs from its digest");
const files=modules(JSON.parse(words),JSON.parse(shapes));
if(files.length!==lock.outputs.length)throw Error("incorrect number of reconstructed Lean sources");
mkdirSync(out,{recursive:true});
for(let i=0;i<files.length;i++) {
 const [name,content]=files[i], expected=lock.outputs[i];
 if(expected.name!==name||expected.sha256!==digest(content))throw Error("source mismatch: "+name);
 writeFileSync(join(resolve(out),name+".lean"),content,"utf8");
}
console.log(JSON.stringify({files:files.length,source_bytes:files.reduce((n,[,s])=>n+Buffer.byteLength(s),0),encoded_bank_sha256:lock.bank}));
