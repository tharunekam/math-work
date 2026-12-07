"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),zlib=require("node:zlib");
const readOriginal=require("./read-file.cjs");
const repository="lefttosolve2/open-math-agents",digest=b=>crypto.createHash("sha256").update(b).digest("hex");
function check(value,reason){if(!value)throw Error(reason);}
function parsePatch(text,expected){
  const commits=[...text.matchAll(/^From ([0-9a-f]{40}) Mon Sep 17 00:00:00 2001\r?$/gm)];
  check(commits.length&&commits.at(-1)[1]===expected,"The patch ends at another source");
  const files=new Set();
  for(let j=0;j<commits.length;j++){
    const part=text.slice(commits[j].index,commits[j+1]?.index??text.length);
    const header=part.split(/\r?\n\r?\n/,1)[0];
    const subject=/^Subject: \[PATCH(?: (\d+)\/(\d+))?\]/m.exec(header);
    check(subject,"Missing patch subject");
    if(commits.length===1){check(!subject[1]||(Number(subject[1])===1&&Number(subject[2])===1),"Partial singleton");}
    else check(Number(subject[1])===j+1&&Number(subject[2])===commits.length,"Partial multi-commit stack");
    const rows=part.split(/\r?\n/).filter(s=>s.startsWith("diff --git "));
    check(rows.length,"A revision has no positive diff header");
    for(const row of rows){
      const m=/^diff --git a\/([^\s"\\]+) b\/([^\s"\\]+)$/.exec(row);
      check(m,"Quoted or unusual diff name requires the original API");
      files.add(m[1]);files.add(m[2]);
    }
  }
  check(!/^(?:This diff is truncated|Patch truncated|Diff suppressed|error: corrupt patch)/mi.test(text),"Truncated response");
  return {tip:expected,commits:commits.map(m=>m[1]),files:[...files].sort()};
}
async function getPatch(row){
  const url="https://github.com/"+repository+"/pull/"+row.number+".patch";
  const reply=await fetch(url,{headers:{"User-Agent":"open-math proof clearance"},signal:AbortSignal.timeout(45000)});
  if(reply.status===403||reply.status===429)throw Error("RATE_LIMITED_ON_PUBLIC_PATCH "+reply.status);
  check(reply.ok,"Public patch HTTP "+reply.status);
  const limit=9*1024*1024,chunks=[];let size=0;
  for await(const chunk of reply.body){size+=chunk.length;check(size<limit,"Large patch requires immutable file listing");chunks.push(chunk);}
  const data=Buffer.concat(chunks),p=parsePatch(data.toString("utf8"),row.headSha);
  return {number:row.number,head:row.headSha,base:row.baseSha,method:"COMPLETE_ORIGINAL_PATCH_STACK",url,bytes:data.length,sha256:digest(data),...p};
}
async function getJson(url){
  const response=await fetch(url,{headers:{Authorization:"Bearer "+process.env.GH_TOKEN,Accept:"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","User-Agent":"open-math proof clearance"},signal:AbortSignal.timeout(45000)});
  check(response.ok,"Original API HTTP "+response.status);return response.json();
}
async function one(row){
  try{return await getPatch(row);}catch(patchError){
    if(patchError.message.startsWith("RATE_LIMITED_"))throw patchError;
    const r=await readOriginal(row,getJson);
    check(r.source_files_read&&r.roster_base===row.baseSha&&r.expected_head===row.headSha&&
      (r.status==="IMMUTABLE_COMPARISON_COMPLETE"||
       (r.status==="PINNED_CHANGED_FILES_COMPLETE"&&r.before.base===row.baseSha&&r.after.base===row.baseSha)),
      "Original files unavailable after "+patchError.message);
    return {number:row.number,head:row.headSha,base:row.baseSha,method:r.status,patch_error:patchError.message,record:r,
      files:[...new Set(r.files.flatMap(f=>[f.filename,f.previous_filename].filter(Boolean)))].sort()};
  }
}
function targetNames(files){
  const green="Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4",p=green.split(".");
  const ancestors=new Set(p.map((x,i)=>i===1||/^H\d+$/.test(x)?"proofs/"+p.slice(0,i+1).join(".")+".lean":null).filter(Boolean));
  return {green:files.filter(f=>ancestors.has(f)||f.startsWith("proofs/"+green+".")||f.startsWith("reductions/"+green+".")),
    green_family:files.filter(f=>/Green14\.W_3_15/.test(f)),
    a262982:files.filter(f=>/a0?262982/i.test(f)),a67599:files.filter(f=>/a0?67599/i.test(f))};
}
async function main(){
  const [manifestFile,rosterFile,dir]=process.argv.slice(2),manifest=JSON.parse(fs.readFileSync(manifestFile)),data=fs.readFileSync(rosterFile);
  check(digest(data)===manifest.roster_sha256,"Bound input roster");const roster=JSON.parse(data);
  check(roster.rows.length===manifest.count&&new Set(roster.rows.map(r=>r.number+":"+r.headSha)).size===manifest.count,"Unique original source versions");
  fs.mkdirSync(dir,{recursive:true});const rows=roster.rows,results=Array(rows.length);let next=0,done=0;const failures=[];
  let throttled=false;
  async function take(){while(next<rows.length&&!throttled){const i=next++,row=rows[i];try{results[i]=await one(row);}catch(e){failures.push([row.number,row.headSha,e.message]);if(/RATE_LIMITED_|Original API HTTP (403|429)/.test(e.message))throttled=true;}if(++done%100===0)console.log(done+"/"+rows.length+" original PR sources processed");await new Promise(resolve=>setTimeout(resolve,220));}}
  await Promise.all(Array.from({length:4},take));
  if(throttled)for(let i=next;i<rows.length;i++)failures.push([rows[i].number,rows[i].headSha,"Original provider rate limit"]);
  const methods={},hits={green:[],green_family:[],a262982:[],a67599:[]};let files=0;
  for(const [i,r]of results.entries())if(r){const row=rows[i];check(r.number===row.number&&r.head===row.headSha&&r.base===row.baseSha,"Original row identity");methods[r.method]=(methods[r.method]||0)+1;files+=r.files.length;for(const[k,names]of Object.entries(targetNames(r.files)))for(const name of names)hits[k].push([r.number,r.head,name]);}
  const packed=zlib.gzipSync(Buffer.from(JSON.stringify(results.filter(Boolean))),{level:9}),report={range:roster.range,roster_sha256:digest(data),count:rows.length,complete:rows.length-failures.length,files,methods,hits,failures,records_sha256:digest(packed)};
  fs.writeFileSync(path.join(dir,"original-sources.json.gz"),packed);fs.writeFileSync(path.join(dir,"summary.json"),JSON.stringify(report,null,2)+"\n");
  console.log("W9061560_SCOPE "+JSON.stringify(report));console.log("W9061560_SCOPE_DATA "+JSON.stringify({bytes:packed.length,sha256:digest(packed)}));
  for(let i=0;i<packed.length;i+=2304)console.log("W9061560_SOURCE_BLOCK "+i+" "+packed.subarray(i,i+2304).toString("base64"));
  check(!failures.length,"Uncovered original sources");
}
module.exports={parsePatch,targetNames};
if(require.main===module)main().catch(e=>{console.error(e);process.exitCode=1;});
