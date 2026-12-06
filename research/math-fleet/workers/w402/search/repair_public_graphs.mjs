/** Rebuild only the five unsent distance alternatives from their immutable pre-repair graph certificates. */
import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,mkdirSync,mkdtempSync,rmSync} from "node:fs";
import {join,dirname} from "node:path";
import {tmpdir} from "node:os";
import {execFileSync} from "node:child_process";
const [worker,out,family="geometric"]=process.argv.slice(2);
if(!worker||!out||!["geometric","direct"].includes(family))throw Error("usage: worker out [geometric|direct]");
const read=(p)=>readFileSync(p,"utf8");
const plan=JSON.parse(read(join(worker,"checker/corrected-graph-candidates.json")));
const repair=JSON.parse(read(join(worker,plan.patch_manifest)));
const digest=(s,alg="sha256")=>createHash(alg).update(s,"utf8").digest("hex");
const temp=mkdtempSync(join(tmpdir(),"w402-checked-source-"));
try {
  if(family==="geometric")execFileSync(process.execPath,[join(worker,"search/share_marked_tables.mjs"),worker,temp],{stdio:"inherit"});
  const rows=family==="geometric"?plan.files:plan.monolithic_alternative;
  const signed=new Set(plan.original_verified_six.map(r=>r.path));
  let changed=0;
  for(const row of rows){
    if(signed.has(row.path))throw Error("a previously signed file was selected");
    let data=read(family==="geometric"?join(temp,row.path):join(worker,row.old_source));
    if(digest(data)!==(row.previous_sha256||row.original))throw Error("unrecognized source bytes: "+row.path);
    let edits=0;
    for(const [oldText,newText] of repair.rules){
      const pieces=data.split(oldText);
      if(pieces.length>2)throw Error("ambiguous proof-term fix: "+row.path);
      if(pieces.length===2){data=pieces.join(newText);edits++;}
    }
    const bytes=Buffer.byteLength(data,"utf8");
    if(edits!==row.fixes.length||bytes!==row.bytes||bytes>524288||digest(data)!==row.sha256||
       digest("blob "+bytes+"\0"+data,"sha1")!==row.blob)throw Error("repaired source identity differs: "+row.path);
    const dest=join(out,row.path);
    mkdirSync(dirname(dest),{recursive:true});writeFileSync(dest,data,"utf8");
    if(edits)changed++;
  }
  if(changed!==5)throw Error("expected exactly five files with shared proof-term changes");
  console.log(JSON.stringify({family,files:rows.length,corrected:changed,originalSignedUntouched:signed.size}));
}finally{rmSync(temp,{recursive:true,force:true})}
