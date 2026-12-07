import {verify} from "./exact_two_cosets.mjs";
import fs from "node:fs";
import path from "node:path";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
const kept=[4,5,6,7,8,9,10,11,12,14,16,18,24,30];
const arity=Number(process.argv[2]),out=path.resolve(process.argv[3]??"receipts");
if(!kept.includes(arity))throw Error("unrecognized arity");fs.mkdirSync(out,{recursive:true});
const source=fs.readFileSync(fileURLToPath(new URL("./exact_two_cosets.mjs",import.meta.url)));
const digest=createHash("sha256").update(source).digest("hex");
const total=arity+Math.floor(arity/2),rows=[];
for(let i=0;i<total;i++){
 let target=path.join(out,`arity${arity}-first${i}.json`),r;
 if(fs.existsSync(target)){r=JSON.parse(fs.readFileSync(target,"utf8"));if(r.source_sha256!==digest||r.first!==i||r.m!==arity)throw Error("stale checkpoint");}
 else {r={...verify(arity,i,i+1),first:i,source_sha256:digest};fs.writeFileSync(target+".pending",JSON.stringify(r)+"\n");fs.renameSync(target+".pending",target);}
 if(r.normalized_assignments!==total**2||r.exceptional.length)throw Error("unexpected persistent observer");
 rows.push(r);console.log("verified",arity,i,total**2);
}
const sum=k=>rows.reduce((n,r)=>n+r[k],0);
const receipt={m:arity,old_label_count:total,assignments:sum("normalized_assignments"),
 exactly_saturated_or_resultant_excluded:sum("exact_saturation_and_resultant"),exact_fallback_assignments:sum("full_cyclotomic_branches"),
 center_or_unit_identically:sum("identically_center_or_on_circle"),finite_character:rows[0].primitive_character,split_prime:rows[0].modular_coprimality_prime,
 persistent_observers:0,source_sha256:digest,node:process.version,github_sha:process.env.GITHUB_SHA??null};
fs.writeFileSync(path.join(out,"complete-"+arity+".json"),JSON.stringify(receipt,null,2)+"\n");
