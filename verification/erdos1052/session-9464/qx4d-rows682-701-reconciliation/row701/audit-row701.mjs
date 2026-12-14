#!/usr/bin/env node
// Read-only authentication of archived original row701 evidence. No Lean or Git writes.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { gunzipSync } from "node:zlib";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=rel=>fs.readFileSync(path.join(root,rel),"utf8");
const h=(()=>{const enc=(function encodeUTF8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return new Uint8Array(a);});const sha256=(function sha256(bytes) {
  const K = [0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const n=Math.ceil((bytes.length+9)/64)*64, raw=new Uint8Array(n);raw.set(bytes);raw[bytes.length]=128;
  const dv=new DataView(raw.buffer);dv.setUint32(n-8,Math.floor(bytes.length/0x20000000));dv.setUint32(n-4,(bytes.length*8)>>>0);
  const rr=(x,n)=>(x>>>n)|(x<<(32-n)),W=new Uint32Array(64);
  for(let base=0;base<n;base+=64){
    for(let i=0;i<16;i++)W[i]=dv.getUint32(base+i*4);
    for(let i=16;i<64;i++){const a=W[i-15],b=W[i-2];W[i]=(W[i-16]+(rr(a,7)^rr(a,18)^(a>>>3))+W[i-7]+(rr(b,17)^rr(b,19)^(b>>>10)))>>>0;}
    let [a,b,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++){const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[i]+W[i])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&b)^(a&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}
    [a,b,c,d,e,f,g,h].forEach((x,i)=>H[i]=(H[i]+x)>>>0);
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
});const sha1=(function sha1(bytes){const n=bytes.length, size=Math.ceil((n+9)/64)*64, p=new Uint8Array(size);p.set(bytes);p[n]=128;const bit=BigInt(n)*8n;for(let i=0;i<8;i++)p[size-1-i]=Number((bit>>BigInt(8*i))&255n);let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;const w=new Uint32Array(80),rol=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;for(let off=0;off<size;off+=64){for(let i=0;i<16;i++){const j=off+4*i;w[i]=((p[j]<<24)|(p[j+1]<<16)|(p[j+2]<<8)|p[j+3])>>>0;}for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let a=h0,b=h1,c=h2,d=h3,e=h4;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|((~b)&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=t;}h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;}return[h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");});const decode64=(function decode64(s){
 if(s.length%4||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("invalid base64");
 const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=new Uint8Array(s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0));let o=0;
 for(let i=0;i<s.length;i+=4){const v=(abc.indexOf(s[i])<<18)|(abc.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:abc.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:abc.indexOf(s[i+3]));if(o<out.length)out[o++]=(v>>>16)&255;if(o<out.length)out[o++]=(v>>>8)&255;if(o<out.length)out[o++]=v&255;}return out;
});const utf8=(function utf8(bytes){let s="";for(let i=0;i<bytes.length;){const a=bytes[i++];if(a<128)s+=String.fromCharCode(a);else if(a<224)s+=String.fromCharCode(((a&31)<<6)|(bytes[i++]&63));else if(a<240)s+=String.fromCharCode(((a&15)<<12)|((bytes[i++]&63)<<6)|(bytes[i++]&63));else {const c=(((a&7)<<18)|((bytes[i++]&63)<<12)|((bytes[i++]&63)<<6)|(bytes[i++]&63))-0x10000;s+=String.fromCharCode(0xd800+(c>>>10),0xdc00+(c&1023));}}return s;});const gitBlob=(function gitBlob(bytes){const h=enc("blob "+bytes.length+"\0"),x=new Uint8Array(h.length+bytes.length);x.set(h);x.set(bytes,h.length);return sha1(x);});const parseOMA=(function parseOMA(log){
 const groups=new Map();let complete=null,rawChunkRecords=0;
 for(const line of log.split("\n")){const i=line.indexOf("OMA_ARTIFACT_V1 ");if(i<0)continue;const tail=line.slice(i+16).trim();if(!tail.startsWith("{")||!tail.endsWith("}"))continue;const r=JSON.parse(tail);
  if(r.record==="complete"){if(complete)throw Error("duplicate complete");complete=r;continue;}
  if(r.record!=="payload"&&r.record!=="chunk")throw Error("unknown record");
  if(typeof r.path!=="string"||r.path.startsWith("/")||r.path.split("/").includes("..")||r.path.includes("\\")||!["file","manifest"].includes(r.kind))throw Error("unsafe export path");
  const key=r.kind+"\0"+r.path;if(!groups.has(key))groups.set(key,{chunks:new Map()});const g=groups.get(key);
  if(r.record==="payload"){if(g.meta)throw Error("duplicate metadata "+r.path);if(!Number.isSafeInteger(r.bytes)||r.bytes<0||!Number.isSafeInteger(r.chunks)||r.chunks<0||r.chunks!==Math.ceil(r.bytes/16384)||!/^[0-9a-f]{64}$/.test(r.sha256)||!/^[0-9a-f]{40}$/.test(r.git_blob))throw Error("bad metadata "+r.path);g.meta=r;}
  else{if(!Number.isSafeInteger(r.index)||r.index<0||!Number.isSafeInteger(r.total)||r.total<1||r.index>=r.total||typeof r.data!=="string"||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(r.data)||g.chunks.has(r.index))throw Error("bad chunk "+r.path);g.chunks.set(r.index,r);rawChunkRecords++;}
 }
 if(!complete)throw Error("missing completion");
 const files=[];for(const [key,g]of groups){const m=g.meta;if(!m||g.chunks.size!==m.chunks)throw Error("incomplete payload "+key);const bytes=new Uint8Array(m.bytes);let offset=0;
  for(let i=0;i<m.chunks;i++){const c=g.chunks.get(i);if(!c||c.total!==m.chunks)throw Error("chunk count mismatch "+m.path);const b=decode64(c.data);if(b.length!==Math.min(16384,m.bytes-offset))throw Error("chunk length mismatch "+m.path);bytes.set(b,offset);offset+=b.length;}
  if(offset!==m.bytes||sha256(bytes)!==m.sha256||gitBlob(bytes)!==m.git_blob)throw Error("payload digest mismatch "+m.path);
  const text=utf8(bytes);if(sha256(enc(text))!==m.sha256)throw Error("UTF8 roundtrip mismatch "+m.path);
  files.push({kind:m.kind,path:m.path,bytes:m.bytes,sha256:m.sha256,git_blob:m.git_blob,chunks:m.chunks,text});
 }
 const manifestPayload=files.find(x=>x.kind==="manifest"&&x.path==="__export_manifest__.json");if(!manifestPayload||files.filter(x=>x.kind==="manifest").length!==1)throw Error("exact manifest missing");
 const cm=complete.manifest;for(const k of ["kind","path","bytes","sha256","git_blob","chunks"])if(cm[k]!==manifestPayload[k])throw Error("complete manifest pin mismatch");
 const manifest=JSON.parse(manifestPayload.text);if(manifest.schema_version!==1||manifest.raw_chunk_bytes!==16384||manifest.max_line_bytes!==24576||JSON.stringify(Object.entries(manifest.context).sort())!==JSON.stringify(Object.entries(complete.context).sort()))throw Error("manifest metadata/context mismatch");
 const byPath=new Map(files.filter(x=>x.kind==="file").map(x=>[x.path,x]));const seen=new Set();let total=0;
 for(const m of manifest.members){if(seen.has(m.path))throw Error("duplicate manifest member");seen.add(m.path);if(m.emitted){const f=byPath.get(m.path);if(!f||["bytes","sha256","git_blob","chunks"].some(k=>m[k]!==f[k]))throw Error("member mismatch "+m.path);total+=m.bytes;}else if(byPath.has(m.path))throw Error("unexpected emitted member "+m.path);}
 if(total!==manifest.emitted_text_bytes||byPath.size!==manifest.members.filter(x=>x.emitted).length)throw Error("manifest completeness mismatch");
 return{files,manifest,complete,rawChunkRecords};
});return {enc,sha256,sha1,decode64,utf8,gitBlob,parseOMA};})();
function recoverRow701Transport(log,h,inflate) {
 const parts={};
 for(const line of log.split("\n")){
  const m=line.match(/\bROW701_TEXT_EXPORT_(BEGIN|CHUNK|END) (\{.*\})\r?$/);if(!m)continue;
  const x=JSON.parse(m[2]);if(!["prepared","complete"].includes(x.stage))throw Error("Unexpected stage");
  const p=parts[x.stage]||(parts[x.stage]={chunks:new Map()});
  if(m[1]==="CHUNK"){if(!Number.isSafeInteger(x.index)||x.index<0||p.chunks.has(x.index)||typeof x.data!=="string")throw Error("Duplicate/invalid chunk");p.chunks.set(x.index,x.data);}
  else{const k=m[1].toLowerCase();if(p[k])throw Error("Duplicate envelope");p[k]=x;}
 }
 if(Object.keys(parts).sort().join(",")!=="complete,prepared")throw Error("Missing stage");
 const out={schema:"row701-memory-gzip-recovery-v1",stages:{}};
 const bind=b=>({bytes:b.length,sha256:h.sha256(b),git_blob:h.gitBlob(b)});
 for(const stage of ["prepared","complete"]){
  const p=parts[stage],e=p.begin;
  if(!e||!p.end||JSON.stringify(e)!==JSON.stringify(p.end)||p.chunks.size!==e.parts||e.schema!=="e1052-row701-text-transport-v1"||e.encoding!=="gzip+base64"||e.chunk_characters!==12000||e.native_acceptance_inferred!==false)throw Error("Invalid envelope");
  let encoded="";for(let i=0;i<e.parts;i++){const chunk=p.chunks.get(i);if(typeof chunk!=="string"||(i<e.parts-1&&chunk.length!==12000)||chunk.length>12000)throw Error("Missing/wrong-width chunk");encoded+=chunk;}
  const compressed=h.decode64(encoded),cb=bind(compressed);if(cb.bytes!==e.compressed.bytes||cb.sha256!==e.compressed.sha256)throw Error("Compressed binding");
  const raw=inflate(compressed),rb=bind(raw);if(rb.bytes!==e.payload.bytes||rb.sha256!==e.payload.sha256)throw Error("Payload binding");
  const payload=JSON.parse(h.utf8(raw));if(payload.schema!=="e1052-row701-complete-text-export-v1"||payload.session!=="sess-20261214-0559-qx4d"||payload.stage!==stage||payload.native_acceptance_inferred!==false||payload.files.length!==e.files||payload.binary_artifact_entries.length!==e.binary_entries)throw Error("Payload schema");
  const seen=new Set(),files=payload.files.map(f=>{if(typeof f.path!=="string"||f.path.startsWith("/")||f.path.split("/").some(x=>!x||x==="."||x==="..")||seen.has(f.path))throw Error("Unsafe/duplicate path");seen.add(f.path);const bytes=h.decode64(f.base64),binding=bind(bytes),text=h.utf8(bytes);if(binding.bytes!==f.bytes||binding.sha256!==f.sha256||h.sha256(h.enc(text))!==f.sha256||h.enc(text).length!==f.bytes)throw Error("File binding "+f.path);return{path:f.path,...binding,text};});
  const metadata=Object.fromEntries(Object.entries(payload).filter(([k])=>k!=="files"));out.stages[stage]={envelope:e,compressed_binding:cb,payload_binding:rb,payload_metadata:metadata,files};
 }
 return out;
}
function auditRow701Core(recovered,frozen,run,jobs,artifacts,h) {
 const checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
 const same=(a,b)=>{const canon=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);return canon(a)===canon(b);};
 const hash=s=>{const b=h.enc(s);return{bytes:b.length,sha256:h.sha256(b),git_blob:h.gitBlob(b)};};
 const bind=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const maps=Object.fromEntries(Object.entries(recovered.stages).map(([s,x])=>[s,new Map(x.files.map(f=>[f.path,f]))]));
 const file=(p,stage="complete")=>{const f=maps[stage].get(p);ck("present:"+stage+":"+p,!!f);return f;};
 const j=p=>JSON.parse(file(p).text);
 const prepare=j("prepare-result.json"),prove=j("prove-result.json"),result=j("proof/result.json"),manifest=j("prepared/source-manifest.json"),generated=j("prepared/source/row701-generated-manifest.json"),request=j("setup/request.json"),proof=j("proof/commands.json"),generation=j("generation/commands.json");
 const head="43648dbf256a431738fafe49ed36ae849677b8b2",claim="98c7ff53817785f190667a9cc48a9c23dbe9ab4b",session="sess-20261214-0559-qx4d",ns="E1052SessionQx4d.Row701",mod="lemmas."+ns,N=generated.segments,M=N+6,total=2*N+15,auditIndex=total-2;
 ck("actual_dynamic_counts",Number.isSafeInteger(N)&&N>=25&&N<=32&&N===prepare.actual_segments&&N===prove.actual_segments&&prepare.source_modules===M&&prove.source_modules===M&&prepare.expected_proof_commands===total&&prepare.axiom_reports_expected===N+23&&prove.axiom_reports===N+23&&prove.commands_passed===total);
 ck("original_run_identity",run.id===49240969258&&run.run_attempt===1&&run.head_sha===head&&run.status==="completed"&&run.conclusion==="success");
 const job=jobs.jobs.find(x=>x.id===151487117967);ck("original_job_identity",!!job&&job.run_id===run.id&&job.head_sha===head&&job.run_attempt===1&&job.status==="completed"&&job.conclusion==="success"&&job.steps.every(x=>x.conclusion==="success"));
 const artifactPins={prepared:{id:16729860223,bytes:3569111,digest:"433aea05c7141a56e886623ce6b293405718e17f826990ad27012d20267cb8e2"},complete:{id:16728708100,bytes:9684344,digest:"6b4e6aebde6977f5ec40f65687c6fc7b02bd0ba3c4bf9681439e0719ce951b4b"}};
 for(const [stage,pin]of Object.entries(artifactPins)){const a=artifacts.find(x=>x.id===pin.id);ck("artifact_API_binding:"+stage,!!a&&a.name==="e1052-row701-"+stage+"-qx4d-49240969258-1"&&a.size_in_bytes===pin.bytes&&a.digest==="sha256:"+pin.digest&&a.workflow_run.id===run.id&&a.workflow_run.head_sha===head&&!a.expired);}
 ck("stage_export_counts",recovered.stages.prepared.files.length===72&&recovered.stages.complete.files.length===307&&recovered.stages.prepared.payload_metadata.binary_artifact_entries.length===3&&recovered.stages.complete.payload_metadata.binary_artifact_entries.length===M+4);
 for(const f of recovered.stages.prepared.files){const c=file(f.path);if(f.path!=="SHA256SUMS")ck("prepared_bytes_preserved:"+f.path,bind(c,f)&&c.text===f.text);}
 ck("request_frozen",same(request,frozen.request)&&file("setup/request.json").sha256==="4625c181bd8aeb230838b9351d7e39e89bf52a5b3ee29aebd9a4c4231382f6ae");
 ck("fixed_generation_bounds",same(request.resources,{command_seconds:300,compiler_threads:1,encoded_actions:794,maximum_segments:32,memory_mib:3500,segment_fuel:32}));
 ck("generated_source_provenance",manifest.source_commit===null&&result.source_commit===null&&manifest.generated_by_control_commit===head&&manifest.claim_commit===claim&&manifest.original_source_commit==="61fa3e91347285df3e135ed9ecc204f34b9a0f56"&&manifest.session_id===session&&manifest.scope==="exact-original-row701-only"&&result.scope===manifest.scope&&result.claim_commit===claim);
 ck("stage_acceptance_boundaries",prepare.status==="prepared"&&prepare.native_row_proved===false&&prepare.proof_acceptance===false&&prove.status==="proved"&&prove.native_row_proved===true&&prepare.head===head&&prove.head===head&&prepare.source_commit===claim&&prove.source_commit===claim&&prepare.source_control_git_rechecks==="passed"&&prove.source_control_git_rechecks==="passed");
 for(const [stage,receipt]of [["prepare",prepare],["prove",prove]])ck("stage_original_identity:"+stage,receipt.session===session&&receipt.packet===701&&receipt.width===4253&&receipt.exponent===53&&receipt.mode==="ordinary"&&receipt.original_position===48&&receipt.run_id==="49240969258"&&receipt.run_attempt==="1"&&receipt.official_stock_accepted===false&&receipt.publication_performed===false&&receipt.root_problem_proved===false);
 const controlPaths=Object.keys(frozen.controls).sort();
 ck("complete_frozen_control_set",controlPaths.length===8&&same(Object.keys(prepare.controls).sort(),controlPaths)&&same(prepare.controls,prove.controls));
 for(const path of controlPaths){const b=hash(frozen.controls[path]);ck("frozen_control_receipt:"+path,bind(b,prepare.controls[path]));const blob=request.control_blobs[path];if(blob)ck("frozen_request_control_pin:"+path,b.git_blob===blob);}
 ck("workflow_exact_bytes",file("setup/workflow.yml").text===frozen.controls[".github/workflows/e1052-row701-qx4d.yml"]);
 for(const [p,key]of [["prepared/source/GenerateRow701.lean","generation/GenerateRow701.lean"],["prepared/source/generate_modules.py","generation/generate_modules.py"],["proof/verify.py","verify.py"]])ck("executed_control_bytes:"+key,file(p).text===frozen.controls["verification/erdos1052/session-qx4d/row701/"+key]);
 for(const dep of request.inputs.filter(x=>x.module))ck("original_dependency:"+dep.module,bind(file("prepared/source/"+dep.path),dep)&&file("prepared/source/"+dep.path).text===frozen.dependencies[dep.path]);
 ck("original_literal_source",file("prepared/source/original/CellOrdinary4253.lean").text===frozen.original&&bind(file("prepared/source/original/CellOrdinary4253.lean"),request.inputs.find(x=>!x.module)));
 ck("independent_contract_binding",bind(file("prepared/source/Row701Contract.lean"),request.contract)&&bind(file("prepared/source/Row701Contract.lean"),prepare.contract_binding)&&same(prepare.contract_binding,prove.contract_binding)&&prepare.contract_commit===request.contract.commit&&prove.contract_commit===request.contract.commit);
 ck("source_manifest_all_copies",file("prepared/source-manifest.json").text===file("proof/source-manifest.json").text&&file("prepared/source-manifest.json").sha256===prepare.source_manifest_sha256&&file("prepared/source-manifest.json").sha256===result.source_manifest_sha256);
 ck("actual_proof_receipt_binding",bind(file("proof/result.json"),prove.proof_receipt));
 const modules=["PureNumericDefault","lemmas.H3ResidualF2f3.Composition","lemmas.H3SegmentedF2f3.Adapter",mod+".Cursors",...Array.from({length:N},(_,i)=>mod+".Segment"+String(i).padStart(2,"0")),mod+".Final","Row701Contract"];
 ck("exact_module_closure",modules.length===M&&same(manifest.sources.map(x=>x.module),modules)&&manifest.inputs.length===1);
 ck("exact_generated_file_closure",generated.files.length===N+2&&same(generated.files.map(x=>x.path),modules.slice(3,-1).map(x=>x.replaceAll(".","/")+".lean")));
 const mask=function(text){let out="",i=0,depth=0,quote=false,line=false;while(i<text.length){const c=text[i],pair=text.slice(i,i+2);if(line){out+=c==="\n"?"\n":" ";if(c==="\n")line=false;i++;}else if(depth){if(pair==="/-"){depth++;out+="  ";i+=2;}else if(pair==="-/"){depth--;out+="  ";i+=2;}else{out+=c==="\n"?"\n":" ";i++;}}else if(quote){if(c==="\\"){out+="  ";i+=2;}else{if(c==='"')quote=false;out+=c==="\n"?"\n":" ";i++;}}else if(pair==="--"){line=true;out+="  ";i+=2;}else if(pair==="/-"){depth=1;out+="  ";i+=2;}else if(c==='"'){quote=true;out+=" ";i++;}else{out+=c;i++;}}if(depth||quote)throw Error("Unterminated Lean comment/string");return out;};
 const available=new Set();
 for(const field of ["sources_before","sources_after","snapshot_sources_after"])ck("source_inventory_length:"+field,result[field].length===M+1);
 for(const src of manifest.sources.concat(manifest.inputs)){
  ck("prepared_source_binding:"+src.path,bind(file("prepared/source/"+src.path),src));
  ck("proof_source_binding:"+src.path,bind(file("proof/project/"+src.path),src));
  for(const field of ["sources_before","sources_after","snapshot_sources_after"])ck(field+":"+src.path,bind(result[field].find(x=>x.path===src.path),src));
  if(src.module){const code=mask(file("proof/project/"+src.path).text),imports=[...code.matchAll(/^\s*import\s+(.+?)\s*$/gm)].flatMap(x=>x[1].split(/\s+/));
   ck("no_forbidden_source:"+src.module,!/\b(sorry|admit|axiom|unsafe|native_decide|ofReduceBool|ofReduceNat|skipKernelTC|implemented_by|extern)\b/.test(code)&&!/^\s*(?:#(?:eval|reduce|check|print|run|exit)\b|(?:run_cmd|initialize|builtin_initialize|elab|macro)\b)/m.test(code));
   ck("closed_imports:"+src.module,imports.length>0&&imports.every(x=>x==="Init"||x.startsWith("Init.")||available.has(x)));
   ck("strict_source_options:"+src.module,[...code.matchAll(/\bset_option\s+(warningAsError|Elab\.async)\s+(\S+)/g)].every(m=>(m[1]==="warningAsError"&&m[2]==="true")||(m[1]==="Elab.async"&&m[2]==="false")));
   if(src.module.startsWith(mod+"."))ck("original_limits:"+src.module,code.includes("set_option maxRecDepth 100000")&&code.includes("set_option maxHeartbeats 30000000"));
   available.add(src.module);
  }
 }
 for(const src of generated.files)ck("generated_manifest_hash:"+src.path,file("prepared/source/"+src.path).sha256===src.sha256);
 const core=["residual_singleton","child_splice","decode_succ","advance_preserves_residual","compose_segments","decode_of_advance","decode_of_segment_and_residual","run_of_residual","run_of_advance","test_of_residual","test_of_advance"].map(x=>"H3ResidualF2f3."+x).concat(["cachedAdvance_eq","checkSegment_sound","checkSegment_preserves_residual"].map(x=>"H3SegmentedF2f3."+x));
 const targets=core.concat([ns+".initial",ns+".cutoff_exact"],Array.from({length:N},(_,i)=>ns+".segment"+String(i).padStart(2,"0")),["residual_closed","position","accepted","closed"].map(x=>ns+"."+x),["position_exact","accepted_exact","closed_exact"].map(x=>ns+"Review."+x));
 ck("exact_named_targets",same(targets,manifest.axiom_targets)&&targets.length===N+23);
 const audit=modules.map(x=>"import "+x+"\n").join("")+"\n"+targets.map(x=>"#print axioms "+x+"\n").join("");
 ck("exact_axiom_audit",file("proof/project/VerificationAxiomAudit.lean").text===audit&&bind(file("proof/project/VerificationAxiomAudit.lean"),result.axiom_audit_source));
 ck("actual_command_counts",proof.length===total&&generation.length===5&&result.commands_total===total&&result.commands_passed===total&&same(generation,prepare.generation_commands));
 const labels=["compiler-version",...modules.flatMap(x=>["compile-"+x,"kernel-"+x]),"compile-axiom-audit","kernel-axiom-audit"];
 ck("actual_command_order",same(labels,proof.map(x=>x.label)));
 const base="/home/runner/work/_temp/result",sdk="/home/runner/work/_temp/row701-sdk",strict=[sdk+"/bin/lean","--trust=0","-j1","-DElab.async=false","-DwarningAsError=true","-M3500"];
 let sampleCount=0,peak=0,elapsed=0;
 for(const [scope,commands]of [["proof",proof],["generation",generation]])for(const [i,c]of commands.entries()){
  const project=base+(scope==="proof"?"/proof/project":"/prepared/source"),env={LANG:"C.UTF-8",LC_ALL:"C.UTF-8",LEAN_PATH:project,PATH:sdk+"/bin:/usr/bin:/bin",TMPDIR:base+"/"+scope+"/tmp"};if(scope==="generation"){env.LEAN_NUM_THREADS="1";env.MALLOC_ARENA_MAX="1";}
  ck(scope+":clean_success:"+i,c.index===i&&c.status==="passed"&&c.exit_code===0&&c.failure_reason===null&&c.elapsed_seconds>=0&&c.elapsed_seconds<c.timeout_seconds+1&&c.rss_limit_mib===3500&&c.rss_sampling_seconds===0.2&&c.peak_sampled_group_rss_bytes<=3500*1048576);
  ck(scope+":exact_environment:"+i,c.cwd===project&&same(c.environment,env));
  for(const kind of ["stdout","stderr","resources"])ck(scope+":stream_binding:"+i+":"+kind,["bytes","sha256"].every(k=>file(scope+"/"+c[kind].path)[k]===c[kind][k]));
  ck(scope+":empty_stderr:"+i,file(scope+"/"+c.stderr.path).bytes===0);
  const samples=file(scope+"/"+c.resources.path).text.trim().split("\n").filter(Boolean).map(x=>JSON.parse(x));
  ck(scope+":all_samples:"+i,samples.length>0&&samples.every(x=>Number.isFinite(x.elapsed_seconds)&&x.elapsed_seconds>=0&&Number.isSafeInteger(x.rss_bytes)&&x.rss_bytes>=0&&Array.isArray(x.pids)&&x.pids.every(Number.isSafeInteger))&&Math.max(...samples.map(x=>x.rss_bytes))===c.peak_sampled_group_rss_bytes);
  sampleCount+=samples.length;peak=Math.max(peak,c.peak_sampled_group_rss_bytes);elapsed+=c.elapsed_seconds;
  let argv;
  if(scope==="proof"){
   if(i===0)argv=[sdk+"/bin/lean","--version"];
   else if(c.label.startsWith("compile-")){const name=i===auditIndex?"VerificationAxiomAudit":modules[(i-1)/2].replaceAll(".","/");argv=strict.concat(["-o",name+".olean",name+".lean"]);}
   else argv=[sdk+"/bin/leanchecker","--verbose",i===total-1?"VerificationAxiomAudit":modules[(i-2)/2]];
   ck("proof:strict_argv:"+i,same(c.argv,argv)&&c.timeout_seconds===(i===0?30:300));
   const stdout=file(scope+"/"+c.stdout.path).text;
   if(i===0)ck("actual_Lean_version",stdout.trim()===result.compiler_version&&stdout.includes("version 4.33.1,")&&stdout.includes("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
   else if(c.label.startsWith("kernel-"))ck("actual_kernel_stdout:"+i,stdout==="replaying "+argv[2]+"\n");
   else if(i!==auditIndex)ck("empty_compile_stdout:"+i,stdout==="");
  }else{
   if(i<3){const dep=modules[i],path=dep.replaceAll(".","/");argv=strict.concat(["-o",path+".olean",path+".lean"]);ck("generation_label:"+i,c.label==="prepare-"+dep&&file(scope+"/"+c.stdout.path).bytes===0);}
   else if(i===3){argv=strict.concat(["--run","GenerateRow701.lean"]);ck("generation_label:3",c.label==="untrusted-full-cursor-generation");}
   else{argv=["/usr/bin/python3","-I",base+"/prepared/source/generate_modules.py"];ck("generation_label:4",c.label==="emit-literal-proof-obligations");}
   ck("generation:exact_argv:"+i,same(c.argv,argv)&&c.timeout_seconds===300);
  }
 }
 const reportText=file("proof/logs/"+String(auditIndex).padStart(3,"0")+"-compile-axiom-audit.stdout").text;
 const reports=reportText.trim().split("\n").map(line=>{const a=line.match(/^'([^']+)' does not depend on any axioms$/),b=line.match(/^'([^']+)' depends on axioms: \[(.*)\]$/);if(a)return{declaration:a[1],axioms:[]};if(b)return{declaration:b[1],axioms:b[2]?b[2].split(", "):[]};throw Error("Unparsed actual axiom line");});
 ck("raw_named_axiom_matrix",same(reports.map(x=>x.declaration),targets)&&reports.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)))&&same(reports,result.axiom_reports));
 const runtime=j("setup/runtime-manifest.json"),install=j("setup/runtime-install.json");
 ck("all_runtime_manifest_copies",file("setup/runtime-manifest.json").text===file("prepared/runtime-manifest.json").text&&file("setup/runtime-manifest.json").text===file("proof/runtime-manifest.json").text&&file("setup/runtime-manifest.json").sha256==="40753b6db32d519395371b13ef4f79db1fa82dad3ec6a11258c399e182511413"&&result.runtime_manifest_sha256===file("setup/runtime-manifest.json").sha256&&prepare.runtime_manifest_sha256===result.runtime_manifest_sha256&&prove.runtime_manifest_sha256===result.runtime_manifest_sha256);
 ck("official_runtime_install_receipt",install.status==="passed"&&install.archive_authenticated===true&&install.proof_executed===false&&install.archive_bytes===570405234&&install.expected_bytes===570405234&&install.archive_sha256==="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"&&install.expected_sha256===install.archive_sha256&&install.url==="https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"&&install.runtime_manifest_sha256===result.runtime_manifest_sha256&&install.runtime_files_and_symlinks===3822);
 ck("runtime_inventory",runtime.files.length===3822&&new Set(runtime.files.map(x=>x.path)).size===3822&&runtime.files.filter(x=>x.kind==="file").reduce((n,x)=>n+x.bytes,0)===801310301&&runtime.toolchain==="leanprover/lean4:v4.33.1"&&runtime.compiler_commit==="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"&&runtime.release_sha256===install.archive_sha256);
 for(const [name,r]of [["prepare_before",prepare.runtime],["prepare_after",prepare.runtime_after],["prove_before",prove.runtime],["prove_after",prove.runtime_after],["strict_before",result.runtime_before],["strict_after",result.runtime_after]]){
  ck("actual_runtime_attestation:"+name,r.status==="passed"&&r.files_and_symlinks===3822&&r.regular_file_bytes===801310301&&r.compiler_commit===runtime.compiler_commit&&r.release_sha256===runtime.release_sha256&&r.toolchain===runtime.toolchain);
  for(const [p,sha]of Object.entries(r.binary_sha256))ck("runtime_binary_binding:"+name+":"+p,runtime.files.find(x=>x.path===p)?.sha256===sha);
 }
 const native=recovered.stages.complete.payload_metadata.binary_artifact_entries,expectedObjects=result.objects.map(x=>"proof/project/"+x.path).concat(request.inputs.filter(x=>x.module).map(x=>"prepared/source/"+x.path.slice(0,-5)+".olean"));
 ck("complete_native_object_index",result.objects.length===M+1&&native.length===M+4&&same(native.map(x=>x.path).sort(),expectedObjects.sort())&&native.every(x=>x.reason==="native_object_retained_in_complete_artifact"));
 for(const o of result.objects)ck("native_object_receipt_binding:"+o.path,native.some(x=>x.path==="proof/project/"+o.path&&x.bytes===o.bytes&&x.sha256===o.sha256));
 for(const old of recovered.stages.prepared.payload_metadata.binary_artifact_entries)ck("prepared_native_index_preserved:"+old.path,native.some(x=>same(x,old)));
 ck("strict_result_limited_acceptance",result.status==="passed"&&result.memory_mib===3500&&result.compile_seconds===300&&result.kernel_seconds===300&&result.stock_checker_verdict===null&&result.upstream_publication===null&&result.runner_sha256==="d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044");
 const entry=prove.canonical_entrypoint;ck("actual_canonical_entrypoint",entry.kind==="in-process Python call"&&entry.function==="main"&&entry.file.endsWith("/verification/erdos1052/session-qx4d/row701/verify.py")&&entry.sys_argv.includes(result.source_manifest_sha256)&&entry.sys_argv.includes(result.runtime_manifest_sha256));
 return{checks,summary:{segments:N,cursors:N+1,compiled_modules:M,proof_commands:total,generation_commands:5,named_axiom_reports:targets.length,resource_samples:sampleCount,peak_sampled_process_group_rss_bytes:peak,recorded_command_seconds:elapsed,source_files:N+2,source_bytes:generated.files.reduce((n,x)=>n+file("prepared/source/"+x.path).bytes,0),source_manifest:hash(file("prepared/source-manifest.json").text),proof_receipt:hash(file("proof/result.json").text),runtime_manifest:hash(file("setup/runtime-manifest.json").text),native_object_entries:native.length,artifact_zip_bodies_independently_verified:false}};
}
function auditRow701Math(recovered,frozen,h) {
 const checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);},by=new Map(recovered.stages.complete.files.map(x=>[x.path,x])),get=path=>{const f=by.get(path);if(!f)throw Error("missing "+path);return f.text;};
 const generated=JSON.parse(get("prepared/source/row701-generated-manifest.json")),N=generated.segments,original=get("prepared/source/original/CellOrdinary4253.lean"),final=get("prepared/source/lemmas/E1052SessionQx4d/Row701/Final.lean"),guard=get("prepared/source/Row701Contract.lean"),cursorsSource=get("prepared/source/lemmas/E1052SessionQx4d/Row701/Cursors.lean");
 const packed=[...original.matchAll(/\b0x[0-9a-fA-F]+\b/g)][0][0];
 const type=(text,name)=>{const m=text.match(new RegExp("theorem\\s+"+name+"\\s*:\\s*([\\s\\S]*?)\\s*:="));if(!m)throw Error("missing theorem "+name);return m[1];};
 const norm=s=>s.replaceAll("WitegRejectedCover.ordinaryRows","ordinaryRows").replaceAll("WitegNumericInstructions.ordinaryCells","ordinaryCells").replaceAll("WitegNumericInstructions.test","test").replaceAll("WitegForest.searchMode","searchMode").replaceAll("WitegForest.Mode.ordinary",".ordinary").replace(/\s+/g,"");
 const signatures={};
 for(const name of ["position","accepted","closed"]){const t=norm(type(original,name));ck("unchanged_final_type:"+name,t===norm(type(final,name)));ck("literal_independent_contract:"+name,t===norm(type(guard,name+"_exact")));signatures[name]=type(guard,name+"_exact").replace(/\s+/g," ").trim();}
 ck("original_exact_triple",norm(type(original,"position"))===norm(`ordinaryRows[48]? = some 4253 ∧ ordinaryCells[48]? = some ${packed}`)&&norm(type(original,"accepted"))===norm(`test .ordinary 4253 ${packed} = true`)&&norm(type(original,"closed"))===norm("(searchMode 4253 53 .ordinary).unresolved = 0"));
 ck("unchanged_full_original_literal",original===frozen.original&&[...original.matchAll(/\b0x[0-9a-fA-F]+\b/g)].length===2&&[...original.matchAll(/\b0x[0-9a-fA-F]+\b/g)].every(x=>x[0]===packed)&&[...guard.matchAll(/\b0x[0-9a-fA-F]+\b/g)].length===2&&[...guard.matchAll(/\b0x[0-9a-fA-F]+\b/g)].every(x=>x[0]===packed));
 const parseBig=function(s){let transformed="",i=0,quote=false;while(i<s.length){const c=s[i];if(quote){transformed+=c;if(c==="\\"){transformed+=s[++i];}else if(c==='"')quote=false;i++;}else if(c==='"'){quote=true;transformed+=c;i++;}else if(/[0-9]/.test(c)){let end=i+1;while(end<s.length&&/[0-9]/.test(s[end]))end++;if(/[.eE]/.test(s[end]||""))throw Error("nonintegral JSON number");transformed+='{"__exact_nat__":"'+s.slice(i,end)+'"}';i=end;}else{if(c==="-")throw Error("negative JSON number");transformed+=c;i++;}}if(quote)throw Error("unclosed JSON string");return JSON.parse(transformed,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)&&Object.keys(v).length===1&&typeof v.__exact_nat__==="string"?BigInt(v.__exact_nat__):v);};
 const raw=get("prepared/source/row701-cursors.json"),data=parseBig(raw),prepared=recovered.stages.prepared.files.find(x=>x.path==="prepared/source/row701-cursors.json");
 ck("raw_cursor_preserved_across_stages",prepared.text===raw);
 ck("full_cursor_metadata",data.session_id==="sess-20261214-0559-qx4d"&&data.row===701n&&data.w===4253n&&data.e===53n&&data.mode==="ordinary"&&data.position===48n&&data.packed===BigInt(packed)&&data.actions===794n&&data.chunk_fuel===32n&&data.complete===true&&data.cursors.length===N+1);
 const cut=1n<<(BigInt(packed)%128n);ck("exact_cutoff",cut===281474976710656n&&data.cutoff===cut);
 let word=BigInt(packed)>>7n;const digits=[];while(word){if(word&1n){digits.push(8);word>>=1n;}else{digits.push(word&2n?1:0);word>>=2n;}}
 let code=0n;for(let i=digits.length-1;i>=0;i--)code=BigInt(digits[i])+9n*code;
 ck("lossless_original_binary_expansion",digits.length===794&&data.cursors[0][1]===code&&String(code).length===758&&h.sha256(h.enc(String(code)))==="9319d7955afa74596b1a13e21a71fae20404b266b77d335dc36c92e2d1801475");
 const counts=Object.fromEntries([0,1,8].map(d=>[String(d),digits.filter(x=>x===d).length]));
 ck("encoded_digit_metadata",["0","1","8"].every(k=>counts[k]===generated.action_counts[k])&&counts[0]===51&&counts[1]===265&&counts[8]===478&&generated.encoded_actions===794&&generated.tail_actions_not_inferred_from_code_length===true);
 ck("actual_segment_bound_and_terminal",N>=25&&N<=32&&generated.segment_fuel===32&&JSON.stringify(generated.terminal_cursor)==="[[],0]");
 ck("full_initial_state",data.cursors[0][0].length===1&&data.cursors[0][0][0][0]===55n&&data.cursors[0][0][0][1].lower===2048n&&data.cursors[0][0][0][1].tags.map(String).join(",")==="31,223,607"&&data.cursors[0][0][0][1].ratio.map(String).join(",")==="1,1");
 let naturalFields=0,stateCount=0,noneStates=0;const nat=n=>{if(typeof n!=="bigint"||n<0n)throw Error("invalid natural field");naturalFields++;return String(n);};
 const state=s=>{if(Object.keys(s).sort().join(",")!=="lower,ratio,tags"||s.ratio.length!==2||!Array.isArray(s.tags))throw Error("state schema");stateCount++;return "⟨"+nat(s.lower)+", ["+s.tags.map(nat).join(", ")+"], ⟨"+s.ratio.map(nat).join(", ")+"⟩⟩";};
 const cursor=c=>{if(c.length!==2||!Array.isArray(c[0]))throw Error("cursor schema");return "(["+c[0].map(item=>{if(item.length!==2)throw Error("item schema");let val;if(item[1]===null){noneStates++;val="none";}else val="some "+state(item[1]);return "("+nat(item[0])+", "+val+")";}).join(",\n    ")+"], "+nat(c[1])+")";};
 for(let i=0;i<=N;i++){
  const c=data.cursors[i],name="cursor"+String(i).padStart(2,"0"),expected="def "+name+" : Cursor :=\n  "+cursor(c)+"\n\n";
  ck("literal_complete_cursor:"+name,cursorsSource.includes(expected));
  ck("exact_instruction_suffix:"+name,c[1]===code/(9n**BigInt(32*i)));
  ck("full_pending_shape:"+name,c[0].length===generated.pending_counts[i]&&(i===N?c[0].length===0&&c[1]===0n:c[0].length>0));
 }
 ck("exact_cursor_definition_inventory",[...cursorsSource.matchAll(/^def cursor\d+ : Cursor :=$/gm)].length===N+1&&generated.pending_counts.length===N+1);
 const compact=s=>s.replace(/\s+/g," ");
 for(let i=0;i<N;i++){
  const a=String(i).padStart(2,"0"),b=String(i+1).padStart(2,"0"),s=get("prepared/source/lemmas/E1052SessionQx4d/Row701/Segment"+a+".lean");
  ck("literal_full_cursor_kernel_segment:"+a,compact(s).includes(`theorem segment${a} : checkSegment WitegSingleExceptions.filter 4253 53 .ordinary 281474976710656 32 cursor${a} cursor${b} = true := by decide +kernel`));
  ck("complete_residual_link:"+a,compact(final).includes(`checkSegment_preserves_residual WitegSingleExceptions.filter 4253 53 .ordinary 281474976710656 32 cursor${a} cursor${b} segment${a}`));
 }
 ck("whole_terminal_cursor",cursorsSource.includes("def cursor"+String(N).padStart(2,"0")+" : Cursor :=\n  ([], 0)\n")&&final.includes("    _ = some 0 := rfl"));
 const accepted=final.slice(final.indexOf("theorem accepted"),final.indexOf("theorem closed"));
 ck("four_original_guard_obligations",accepted.includes("apply test_of_residual .ordinary 4253 "+packed)&&[...accepted.matchAll(/· decide \+kernel/g)].length===4&&accepted.includes("rw [cutoff_exact]")&&accepted.includes("rw [initial] at h"));
 ck("exact_original_price_and_configuration",compact(cursorsSource).includes("residual WitegSingleExceptions.filter (WitegRawTerminals.valueAt (makeConfig 4253 53 .ordinary).tailCap (WitegDyadicFast.fastTable 4253 53 281474976710656)) (makeConfig 4253 53 .ordinary) c.1 c.2"));
 ck("qx4d_and_inherited_credit",final.includes("sessionqx4d")&&final.includes("f2f3")&&final.includes("session7a76")&&final.includes("PureNumericDefault"));
 const generator=get("prepared/source/GenerateRow701.lean"),emitter=get("prepared/source/generate_modules.py");
 ck("generator_full_terminal_stop",generator.includes("while !current.1.isEmpty do")&&generator.includes("if chunk >= 32 then")&&generator.includes("unless current.1.isEmpty && current.2 == 0 do")&&generator.includes("cachedAdvance WitegSingleExceptions.filter 4253 53 .ordinary\n        cut 32 current.1 current.2")&&generator.includes("writeData cursors true"));
 ck("emitter_terminal_and_bound",emitter.includes('assert data["complete"] is True')&&emitter.includes("assert 25 <= segments <= 32")&&emitter.includes("assert cursors[-1] == [[], 0]")&&emitter.includes('"tail_actions_not_inferred_from_code_length": True'));
 let indexLines=0;
 const metadata=new Map(recovered.stages.complete.files.map(x=>[x.path,x]));
 for(const n of recovered.stages.complete.payload_metadata.binary_artifact_entries)metadata.set(n.path,n);
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 for(const [stage,record]of Object.entries(recovered.stages)){
  metadata.set("exports/"+stage+"/payload.json.gz",record.compressed_binding);
  const envelope=JSON.stringify(sort(record.envelope),null,2)+"\n",bytes=h.enc(envelope);metadata.set("exports/"+stage+"/envelope.json",{bytes:bytes.length,sha256:h.sha256(bytes)});
 }
 for(const [path,prefix]of [["SHA256SUMS",""],["prepared/SHA256SUMS","prepared/"],["proof/SHA256SUMS","proof/"]])for(const line of get(path).trim().split("\n")){
  const m=line.match(/^([0-9a-f]{64})  (.+)$/);ck("checksum_line:"+path+":"+indexLines,!!m);const full=prefix+m[2],entry=metadata.get(full);ck("checksum_binding:"+full,!!entry&&entry.sha256===m[1]);indexLines++;
 }
 return{checks,summary:{signatures,packed,encoded_instructions:digits.length,action_counts:counts,cutoff:String(cut),cutoff_exponent:String(BigInt(packed)%128n),initial_code_decimal_digits:String(code).length,segments:N,cursors:N+1,natural_fields_losslessly_compared:naturalFields,some_states:stateCount,none_states:noneStates,terminal:"([], 0)",total_executed_actions_inferred_from_encoded_length:false,checksum_index_lines:indexLines,cursor:{bytes:by.get("prepared/source/row701-cursors.json").bytes,sha256:by.get("prepared/source/row701-cursors.json").sha256,git_blob:by.get("prepared/source/row701-cursors.json").git_blob}}};
}
const recovered=recoverRow701Transport(read("transport.log"),h,gunzipSync);
const request=JSON.parse(read("frozen/controls/verification/erdos1052/session-qx4d/row701/request.json"));
const frozen={request,controls:{},dependencies:{},original:read("frozen/inputs/original/CellOrdinary4253.lean")};
for(const p of Object.keys(request.control_blobs).concat("verification/erdos1052/session-qx4d/row701/request.json"))frozen.controls[p]=read("frozen/controls/"+p);
for(const dep of request.inputs.filter(x=>x.module))frozen.dependencies[dep.path]=read("frozen/inputs/"+dep.path);
const run=JSON.parse(read("api/run.json")),jobs=JSON.parse(read("api/jobs.json")),artifacts=JSON.parse(read("api/artifacts.json")).artifacts;
const core=auditRow701Core(recovered,frozen,run,jobs,artifacts,h),math=auditRow701Math(recovered,frozen,h);
const transport=[];
for(const [stage,data]of Object.entries(recovered.stages)){
 const raw=read("transport/"+stage+".payload.json"),b=h.enc(raw);if(b.length!==data.payload_binding.bytes||h.sha256(b)!==data.payload_binding.sha256||h.gitBlob(b)!==data.payload_binding.git_blob)throw Error("Raw payload differs");
 for(const f of data.files){const text=read("export/"+stage+"/"+f.path),bytes=h.enc(text),passed=text===f.text&&bytes.length===f.bytes&&h.sha256(bytes)===f.sha256&&h.gitBlob(bytes)===f.git_blob&&h.utf8(bytes)===f.text;transport.push({stage,path:f.path,passed});if(!passed)throw Error("Archived export differs: "+stage+"/"+f.path);}
}
let repo=root;
while(!fs.existsSync(path.join(repo,"lemmas","E1052SessionQx4d","Row701"))){const parent=path.dirname(repo);if(parent===repo)throw Error("Cannot locate attached row701 sources");repo=parent;}
const attachments=JSON.parse(read("source-attachments.json"));
for(const f of attachments){const b=h.enc(fs.readFileSync(path.join(repo,f.path),"utf8"));if(b.length!==f.bytes||h.sha256(b)!==f.sha256||h.gitBlob(b)!==f.git_blob)throw Error("Attached source differs: "+f.path);}
const saved=JSON.parse(read("checks.json"));
if(JSON.stringify(core.checks)!==JSON.stringify(saved.core)||JSON.stringify(math.checks)!==JSON.stringify(saved.mathematical)||JSON.stringify(transport)!==JSON.stringify(saved.transport))throw Error("Recorded checks differ");
console.log(JSON.stringify({status:"passed",export_file_checks:transport.length,core_checks:core.checks.length,mathematical_checks:math.checks.length,source_files:attachments.length,actual_gate:core.summary,mathematical_audit:math.summary},null,2));
