#!/usr/bin/env node
// Read-only retrospective audit of the original b74a row667 run.
// No Lean invocation, proof edits, generation, network access, or Git writes.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
const root=path.dirname(fileURLToPath(import.meta.url));
const read=rel=>fs.readFileSync(path.join(root,rel),"utf8");
const helpers=(()=>{const enc=(function encodeUTF8(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return new Uint8Array(a);});const sha256=(function sha256(bytes) {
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
function auditRow667Core(p,frozen,run,jobs,artifacts,h) {
 const checks=[]; const ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
 const files=new Map(p.files.map(x=>[x.path,x]));
 const file=x=>{ck("present:"+x,files.has(x));return files.get(x);};
 const bind=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const hash=s=>({bytes:h.enc(s).length,sha256:h.sha256(h.enc(s)),git_blob:h.gitBlob(h.enc(s))});
 const j=x=>JSON.parse(file(x).text),same=(a,b)=>{const canon=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);return canon(a)===canon(b); };
 const input="bbe2747430151940b2d69afb0a8ab9116a577c22",session="sess-20261214-0559-b74a",ns="E1052SessionB74a.Row667",mod="lemmas."+ns;
 const pipeline=j("pipeline-result.json"),result=j("verification/result.json"),manifest=j("candidate/source-manifest.json"),generated=j("candidate/row667-generated-manifest.json"),bundle=j("bundle-manifest.json");
 const proof=j("verification/commands.json"),generation=j("generation/commands.json");
 ck("transport_counts",p.files.length===274&&p.rawChunkRecords===482&&p.manifest.members.length===305&&p.manifest.members.filter(x=>x.emitted).length===273&&p.manifest.members.filter(x=>!x.emitted).length===32&&p.manifest.emitted_text_bytes===5210338);
 ck("run_identity",run.id===49232630537&&run.run_attempt===1&&run.head_sha===input&&run.status==="completed"&&run.conclusion==="success");
 const job=jobs.jobs.find(x=>x.id===151459921972);
 ck("job_identity",!!job&&job.run_id===run.id&&job.name==="Original packet 667"&&job.status==="completed"&&job.conclusion==="success"&&job.steps.every(x=>x.conclusion==="success"));
 const art=artifacts.find(x=>x.id===16724379479);
 ck("artifact_API_metadata",!!art&&art.name===`e1052-h3-b74a-667-${input}-attempt1`&&art.workflow_run.id===run.id&&art.workflow_run.head_sha===input&&art.size_in_bytes===7814414&&art.digest==="sha256:4c02f0115d96e965e6ae72c4e942942c90b7e5a96018d4ab7dd62e855772b103");
 ck("export_context",p.complete.context.GITHUB_RUN_ID==="49232630537"&&p.complete.context.GITHUB_RUN_ATTEMPT==="1"&&p.complete.context.GITHUB_SHA===input&&p.complete.context.row===667&&p.complete.context.session_id===session&&p.complete.context.artifact_id==="16724379479"&&p.complete.context.artifact_digest===art.digest.slice(7)&&p.complete.context.pipeline_status==="passed"&&p.complete.context.export_is_not_a_proof_verdict===true);
 ck("bundle_pin",file("bundle-manifest.json").sha256==="fd80cf260bdde07dacd9d4ff53960ea642164cb4b8d105b8a8587e29ced4b563"&&file("bundle-manifest.json").text===frozen.bundle);
 ck("workflow_bundle_and_runner_pins",frozen.workflow.includes(file("bundle-manifest.json").sha256)&&frozen.workflow.includes("be4880620313dbe343d1e423a2684fe9d5d70753ca35e84717a2e5872135f0e5")&&frozen.workflow.includes("lean-4.33.1-linux.tar.zst")&&frozen.workflow.includes("890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"));
 for(const [key,bpath]of [["pipeline","harness/pipeline.py"],["exporter","harness/export_text.py"]])ck("frozen_control:"+key,bind(hash(frozen[key]),bundle.files.find(x=>x.path===bpath)));
 ck("original_immutable_source",file("candidate/original/CellOrdinary23021.lean").text===frozen.original&&file("candidate/original/CellOrdinary23021.lean").git_blob==="e1855a5e2e5eb4a79d97340daee6381a2c3fe01b");
 for(const [key,path]of [["pure","PureNumericDefault.lean"],["composition","lemmas/H3ResidualF2f3/Composition.lean"],["adapter","lemmas/H3SegmentedF2f3/Adapter.lean"]])ck("immutable_dependency:"+key,file("candidate/"+path).text===frozen[key]&&bind(file("candidate/"+path),bundle.dependencies.find(x=>x.path===path)));
 ck("verifier_binding",bind(file("verification/verify.py"),bundle.files.find(x=>x.path==="harness/verify.py"))&&file("verification/verify.py").git_blob==="c9f4217694fffe739d449530ba513a704cc8c6be"&&result.runner_sha256===file("verification/verify.py").sha256);
 ck("generated_provenance",manifest.source_commit===null&&result.source_commit===null&&manifest.generation_input_commit===input&&manifest.original_source_commit==="61fa3e91347285df3e135ed9ecc204f34b9a0f56"&&manifest.claim_commit==="4521bf4e1049b56d3041401fbeafe291642ce2f5"&&manifest.session_id===session);
 ck("source_manifest_three_way",file("candidate/source-manifest.json").text===file("verification/source-manifest.json").text&&result.source_manifest_sha256===file("candidate/source-manifest.json").sha256&&bind(file("candidate/source-manifest.json"),pipeline.generated_source_manifest));
 const expectModules=["PureNumericDefault","lemmas.H3ResidualF2f3.Composition","lemmas.H3SegmentedF2f3.Adapter",mod+".Cursors",...Array.from({length:22},(_,i)=>mod+".Segment"+String(i).padStart(2,"0")),mod+".Final","review.Row667Contract"];
 ck("exact_28_module_closure",same(manifest.sources.map(x=>x.module),expectModules));
 ck("exact_24_generated_source_list",same(generated.files.map(x=>x.path),expectModules.slice(3,-1).map(x=>x.replaceAll(".","/")+".lean")));
 const mask=function(text){let out="",i=0,depth=0,quote=false,line=false;while(i<text.length){const c=text[i],pair=text.slice(i,i+2);if(line){out+=c==="\n"?"\n":" ";if(c==="\n")line=false;i++;}else if(depth){if(pair==="/-"){depth++;out+="  ";i+=2;}else if(pair==="-/"){depth--;out+="  ";i+=2;}else{out+=c==="\n"?"\n":" ";i++;}}else if(quote){if(c==="\\"){out+="  ";i+=2;}else{if(c==='"')quote=false;out+=c==="\n"?"\n":" ";i++;}}else if(pair==="--"){line=true;out+="  ";i+=2;}else if(pair==="/-"){depth=1;out+="  ";i+=2;}else if(c==='"'){quote=true;out+=" ";i++;}else{out+=c;i++;}}if(depth||quote)throw Error("unterminated Lean comments/string");return out;};
 const available=new Set();
 for(const s of [...manifest.sources,...manifest.inputs]){
   ck("source_candidate_binding:"+s.path,bind(file("candidate/"+s.path),s));
   ck("source_snapshot_binding:"+s.path,bind(file("verification/project/"+s.path),s));
   for(const field of ["sources_before","sources_after","snapshot_sources_after"]){const b=result[field].find(x=>x.path===s.path);ck(field+":"+s.path,!!b&&bind(b,s));}
   if(s.module){
    const code=mask(file("candidate/"+s.path).text),imports=[...code.matchAll(/^\s*import\s+(.+?)\s*$/gm)].flatMap(m=>m[1].split(/\s+/));
    ck("no_disallowed_commands:"+s.module,!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b/.test(code)&&!/^\s*(?:#(?:eval|reduce|check|print|run|exit)\b|(?:run_cmd|initialize|builtin_initialize|elab|macro)\b)/m.test(code));
    ck("closed_imports:"+s.module,imports.length>0&&imports.every(x=>x==="Init"||x.startsWith("Init.")||available.has(x)));
    ck("strict_options:"+s.module,[...code.matchAll(/\bset_option\s+(warningAsError|Elab\.async)\s+(\S+)/g)].every(m=>(m[1]==="warningAsError"&&m[2]==="true")||(m[1]==="Elab.async"&&m[2]==="false")));
    if(s.module.startsWith(mod+"."))ck("original_recursion_heartbeat_limits:"+s.module,code.includes("set_option maxRecDepth 100000")&&code.includes("set_option maxHeartbeats 30000000"));
    available.add(s.module);
   }
 }
 for(const s of generated.files)ck("emitter_manifest_binding:"+s.path,s.sha256===file("candidate/"+s.path).sha256);
 const core=["residual_singleton","child_splice","decode_succ","advance_preserves_residual","compose_segments","decode_of_advance","decode_of_segment_and_residual","run_of_residual","run_of_advance","test_of_residual","test_of_advance"].map(x=>"H3ResidualF2f3."+x).concat(["cachedAdvance_eq","checkSegment_sound","checkSegment_preserves_residual"].map(x=>"H3SegmentedF2f3."+x));
 const targets=core.concat([ns+".initial",ns+".cutoff_exact"],Array.from({length:22},(_,i)=>ns+".segment"+String(i).padStart(2,"0")),["residual_closed","position","accepted","closed"].map(x=>ns+"."+x),["position_exact","accepted_exact","closed_exact"].map(x=>ns+"Review."+x));
 ck("exact_45_named_axiom_targets",same(targets,manifest.axiom_targets)&&targets.length===45);
 const expectedAudit=expectModules.map(x=>"import "+x+"\n").join("")+"\n"+targets.map(x=>"#print axioms "+x+"\n").join("");
 ck("axiom_audit_exact_source",file("verification/project/VerificationAxiomAudit.lean").text===expectedAudit&&bind(file("verification/project/VerificationAxiomAudit.lean"),result.axiom_audit_source));
 ck("exact_command_counts",proof.length===59&&generation.length===5&&result.commands_total===59&&result.commands_passed===59&&pipeline.commands_total===59&&pipeline.commands_passed===59);
 const labels=["compiler-version",...expectModules.flatMap(x=>["compile-"+x,"kernel-"+x]),"compile-axiom-audit","kernel-axiom-audit"];
 ck("exact_proof_command_order",same(labels,proof.map(x=>x.label)));
 const project="/home/runner/work/math-work/math-work/results/row-667/verification/project",runtime="/home/runner/work/_temp/lean-4.33.1-linux";
 let resourceSamples=0,peak=0,elapsed=0;
 for(const [scope,commands]of [["verification",proof],["generation",generation]])for(const [i,c]of commands.entries()){
   ck(`${scope}:command_success:${i}`,c.index===i&&c.status==="passed"&&c.exit_code===0&&c.failure_reason===null&&c.elapsed_seconds<=c.timeout_seconds+1&&c.rss_limit_mib===3500&&c.rss_sampling_seconds===0.2&&c.peak_sampled_group_rss_bytes<=3500*1048576);
   const cp=project.replace("/verification/","/"+scope+"/"),env={LANG:"C.UTF-8",LC_ALL:"C.UTF-8",LEAN_PATH:cp,PATH:runtime+"/bin:/usr/bin:/bin",TMPDIR:cp.replace("/project","/tmp")};
   ck(`${scope}:environment:${i}`,c.cwd===cp&&Object.keys(env).length===Object.keys(c.environment).length&&Object.entries(env).every(([k,v])=>c.environment[k]===v));
   for(const k of ["stdout","stderr","resources"])ck(`${scope}:log_binding:${i}:${k}`,["bytes","sha256"].every(t=>file(scope+"/"+c[k].path)[t]===c[k][t]));
   ck(`${scope}:clean_stderr:${i}`,file(scope+"/"+c.stderr.path).bytes===0);
   const samples=file(scope+"/"+c.resources.path).text.trim().split("\n").filter(Boolean).map(x=>JSON.parse(x));
   ck(`${scope}:resource_samples:${i}`,samples.length>0&&samples.every(x=>typeof x.elapsed_seconds==="number"&&x.elapsed_seconds>=0&&Number.isSafeInteger(x.rss_bytes)&&x.rss_bytes>=0&&Array.isArray(x.pids)&&x.pids.every(Number.isSafeInteger))&&Math.max(...samples.map(x=>x.rss_bytes))===c.peak_sampled_group_rss_bytes);
   resourceSamples+=samples.length;peak=Math.max(peak,c.peak_sampled_group_rss_bytes);elapsed+=c.elapsed_seconds;
   if(scope==="verification"){
    let argv;
    if(i===0)argv=[runtime+"/bin/lean","--version"];
    else if(c.label.startsWith("compile-")){const s=i===57?"VerificationAxiomAudit":expectModules[(i-1)/2].replaceAll(".","/");argv=[runtime+"/bin/lean","--trust=0","-j1","-DElab.async=false","-DwarningAsError=true","-M3500","-o",s+".olean",s+".lean"];}
    else argv=[runtime+"/bin/leanchecker","--verbose",i===58?"VerificationAxiomAudit":expectModules[(i-2)/2]];
    ck(`verification:strict_exact_argv:${i}`,same(c.argv,argv)&&c.timeout_seconds===(i===0?30:300));
    const stdout=file(scope+"/"+c.stdout.path).text;
    if(i===0)ck("compiler_version_actual_stdout",stdout.trim()===result.compiler_version&&stdout.includes("version 4.33.1,")&&stdout.includes("commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
    else if(c.label.startsWith("kernel-"))ck("kernel_stdout:"+i,stdout==="replaying "+argv[2]+"\n");
    else if(i!==57)ck("clean_source_compile_stdout:"+i,stdout==="");
   }
 }
 const reports=file("verification/logs/057-compile-axiom-audit.stdout").text.trim().split("\n").map(line=>{const empty=line.match(/^'([^']+)' does not depend on any axioms$/),full=line.match(/^'([^']+)' depends on axioms: \[(.*)\]$/);if(empty)return{declaration:empty[1],axioms:[]};if(full)return{declaration:full[1],axioms:full[2]?full[2].split(", "):[]};throw Error("unparsed axiom line");});
 ck("named_axiom_stdout_complete",same(reports.map(x=>x.declaration),targets)&&reports.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)))&&same(reports,result.axiom_reports)&&same(reports,pipeline.axiom_reports));
 const rt=j("verification/runtime-manifest.json");
 ck("runtime_hash",file("verification/runtime-manifest.json").sha256===result.runtime_manifest_sha256&&result.runtime_manifest_sha256===pipeline.runtime_manifest_sha256);
 ck("runtime_inventory",rt.files.length===17505&&new Set(rt.files.map(x=>x.path)).size===17505&&rt.files.filter(x=>x.kind==="file").reduce((s,x)=>s+x.bytes,0)===3037354159&&rt.toolchain==="leanprover/lean4:v4.33.1"&&rt.compiler_commit==="819816b2e0a3bf405af45ae5c7af2491d8f5bee6"&&rt.release_sha256==="890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235");
 for(const b of ["runtime_before","runtime_after"]){ck("runtime_attestation:"+b,result[b].status==="passed"&&result[b].files_and_symlinks===17505&&result[b].regular_file_bytes===3037354159&&["toolchain","compiler_commit","release_sha256"].every(k=>result[b][k]===rt[k]));for(const [path,sha]of Object.entries(result[b].binary_sha256))ck("runtime_binary:"+b+":"+path,rt.files.find(x=>x.path===path)?.sha256===sha);}
 ck("native_object_index",result.objects.length===29&&result.objects.every(x=>{const m=p.manifest.members.find(a=>a.path==="verification/project/"+x.path);return m&&!m.emitted&&m.reason==="native_object_in_artifact"&&m.bytes===x.bytes&&m.sha256===x.sha256;}));
 ck("exact_limited_acceptance",result.status==="passed"&&pipeline.status==="passed"&&pipeline.exact_original_row_accepted===667&&result.stock_checker_verdict===null&&result.upstream_publication===null&&pipeline.stock_checker_verdict===null&&pipeline.upstream_publication===null&&result.memory_mib===3500&&result.compile_seconds===300&&result.kernel_seconds===300);
 const invocation=j("verifier-command.json");ck("verifier_parent_success",invocation.exit_code===0&&file("verifier.stderr").bytes===0&&invocation.argv.includes(file("candidate/source-manifest.json").sha256)&&invocation.argv.includes(file("verification/runtime-manifest.json").sha256));
 return {checks,summary:{proof_commands:59,generation_commands:5,compiled_proof_modules:28,extra_axiom_module:1,axiom_reports:45,resource_samples:resourceSamples,max_sampled_group_rss_bytes:peak,recorded_command_seconds:elapsed,source_files:24,source_bytes:generated.files.reduce((s,x)=>s+files.get("candidate/"+x.path).bytes,0),original_source:hash(frozen.original),generated_manifest:hash(file("candidate/row667-generated-manifest.json").text),candidate_manifest:hash(file("candidate/source-manifest.json").text)}};
}
function auditRow667Math(p) {
 const checks=[],ck=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);},by=new Map(p.files.map(x=>[x.path,x])),get=path=>by.get(path).text;
 const manifest=JSON.parse(get("candidate/row667-generated-manifest.json")),bundle=JSON.parse(get("bundle-manifest.json")),row=bundle.rows.find(x=>x.packet===667),packed=row.packed;
 const original=get("candidate/original/CellOrdinary23021.lean"),final=get("candidate/lemmas/E1052SessionB74a/Row667/Final.lean"),guard=get("candidate/review/Row667Contract.lean"),cursorsSource=get("candidate/lemmas/E1052SessionB74a/Row667/Cursors.lean");
 const type=(text,name)=>{const m=text.match(new RegExp("theorem\\s+"+name+"\\s*:\\s*([\\s\\S]*?)\\s*:="));if(!m)throw Error("missing literal theorem "+name);return m[1];};
 const norm=s=>s.replaceAll("WitegRejectedCover.ordinaryRows","ordinaryRows").replaceAll("WitegNumericInstructions.ordinaryCells","ordinaryCells").replaceAll("WitegNumericInstructions.test","test").replaceAll("WitegForest.searchMode","searchMode").replaceAll("WitegForest.Mode.ordinary",".ordinary").replace(/\s+/g,"");
 const signatures={};
 for(const name of ["position","accepted","closed"]){const t=norm(type(original,name));ck("unchanged_final_type:"+name,t===norm(type(final,name)));ck("independent_literal_guard_type:"+name,t===norm(type(guard,name+"_exact")));signatures[name]=type(guard,name+"_exact").replace(/\s+/g," ").trim();}
 ck("original_signature_metadata",norm(type(original,"position"))===norm(`ordinaryRows[770]? = some 23021 ∧ ordinaryCells[770]? = some ${packed}`)&&norm(type(original,"accepted"))===norm(`test .ordinary 23021 ${packed} = true`)&&norm(type(original,"closed"))===norm("(searchMode 23021 53 .ordinary).unresolved = 0"));
 ck("full_certificate_literals",Array.from(original.matchAll(/\b0x[0-9a-fA-F]+\b/g)).every(x=>x[0]===packed)&&Array.from(guard.matchAll(/\b0x[0-9a-fA-F]+\b/g)).length===2&&Array.from(guard.matchAll(/\b0x[0-9a-fA-F]+\b/g)).every(x=>x[0]===packed));
 const parseBig=function(s){let transformed="",i=0,quote=false;while(i<s.length){const c=s[i];if(quote){transformed+=c;if(c==="\\"){transformed+=s[++i];}else if(c==='"')quote=false;i++;}else if(c==='"'){quote=true;transformed+=c;i++;}else if(/[0-9]/.test(c)){let end=i+1;while(end<s.length&&/[0-9]/.test(s[end]))end++;if(/[.eE]/.test(s[end]||""))throw Error("nonintegral JSON number");transformed+='{"__exact_nat__":"'+s.slice(i,end)+'"}';i=end;}else{if(c==="-")throw Error("negative JSON number");transformed+=c;i++;}}if(quote)throw Error("unclosed JSON string");return JSON.parse(transformed,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)&&Object.keys(v).length===1&&typeof v.__exact_nat__==="string"?BigInt(v.__exact_nat__):v);};
 const raw=get("candidate/row667-cursors.json"),data=parseBig(raw);
 ck("raw_cursor_copy_unchanged",get("generation/project/row667-cursors.json")===raw);
 ck("full_cursor_metadata",data.session_id==="sess-20261214-0559-b74a"&&data.row===667n&&data.w===23021n&&data.e===53n&&data.mode==="ordinary"&&data.position===770n&&data.packed===BigInt(packed)&&data.actions===691n&&data.chunk_fuel===32n);
 const cut=1n<<(BigInt(packed)%128n);ck("exact_cutoff",cut===1125899906842624n&&data.cutoff===cut);
 let word=BigInt(packed)>>7n;const digits=[];while(word){if(word&1n){digits.push(8);word>>=1n;}else{digits.push(word&2n?1:0);word>>=2n;}}
 let code=0n;for(let i=digits.length-1;i>=0;i--)code=BigInt(digits[i])+9n*code;
 ck("lossless_original_binary_expansion",digits.length===691&&data.cursors[0][1]===code&&data.cursors.length===23);
 const counts=Object.fromEntries([0,1,8].map(d=>[String(d),digits.filter(x=>x===d).length]));ck("encoded_action_counts",["0","1","8"].every(k=>counts[k]===manifest.action_counts[k])&&counts[0]===35&&counts[1]===231&&counts[8]===425);
 ck("initial_full_state",data.cursors[0][0].length===1&&data.cursors[0][0][0][0]===55n&&data.cursors[0][0][0][1].lower===2048n&&data.cursors[0][0][0][1].tags.map(String).join(",")==="31,223,607"&&data.cursors[0][0][0][1].ratio.map(String).join(",")==="1,1");
 let naturalFields=0,stateCount=0,noneStates=0;const nat=n=>{if(typeof n!=="bigint"||n<0n)throw Error("invalid natural field");naturalFields++;return String(n);};
 const state=s=>{if(Object.keys(s).sort().join(",")!=="lower,ratio,tags"||s.ratio.length!==2||!Array.isArray(s.tags))throw Error("state schema");stateCount++;return "⟨"+nat(s.lower)+", ["+s.tags.map(nat).join(", ")+"], ⟨"+s.ratio.map(nat).join(", ")+"⟩⟩";};
 const cursor=c=>{if(c.length!==2||!Array.isArray(c[0]))throw Error("cursor schema");return "(["+c[0].map(item=>{if(item.length!==2)throw Error("item schema");let val;if(item[1]===null){noneStates++;val="none";}else val="some "+state(item[1]);return "("+nat(item[0])+", "+val+")";}).join(",\n    ")+"], "+nat(c[1])+")";};
 for(let i=0;i<23;i++){const c=data.cursors[i],name="cursor"+String(i).padStart(2,"0"),expected="def "+name+" : Cursor :=\n  "+cursor(c)+"\n\n";
   ck("literal_complete_cursor:"+name,cursorsSource.includes(expected));
   ck("exact_remaining_instruction_code:"+name,c[1]===code/(9n**BigInt(Math.min(32*i,691))));
   ck("pending_shape:"+name,c[0].length===manifest.pending_counts[i]&&(i===22?c[0].length===0&&c[1]===0n:c[0].length>0));
 }
 const compact=s=>s.replace(/\s+/g," ");
 for(let i=0;i<22;i++){const a=String(i).padStart(2,"0"),b=String(i+1).padStart(2,"0"),s=get("candidate/lemmas/E1052SessionB74a/Row667/Segment"+a+".lean");
   ck("original_full_cursor_kernel_segment:"+a,compact(s).includes(`theorem segment${a} : checkSegment WitegSingleExceptions.filter 23021 53 .ordinary 1125899906842624 32 cursor${a} cursor${b} = true := by decide +kernel`));
   ck("residual_composition_link:"+a,compact(final).includes(`checkSegment_preserves_residual WitegSingleExceptions.filter 23021 53 .ordinary 1125899906842624 32 cursor${a} cursor${b} segment${a}`));
 }
 ck("terminal_full_cursor_and_residual",cursorsSource.includes("def cursor22 : Cursor :=\n  ([], 0)\n")&&final.includes("    _ = some 0 := rfl"));
 const accepted=final.slice(final.indexOf("theorem accepted"),final.indexOf("theorem closed"));
 ck("all_original_guard_obligations",accepted.includes("apply test_of_residual .ordinary 23021 "+packed)&&[...accepted.matchAll(/· decide \+kernel/g)].length===4&&accepted.includes("rw [cutoff_exact]")&&accepted.includes("rw [initial] at h"));
 ck("original_price_cache_and_configuration",compact(cursorsSource).includes("residual WitegSingleExceptions.filter (WitegRawTerminals.valueAt (makeConfig 23021 53 .ordinary).tailCap (WitegDyadicFast.fastTable 23021 53 1125899906842624)) (makeConfig 23021 53 .ordinary) c.1 c.2"));
 let indexLines=0;
 for(const [path,prefix]of [["SHA256SUMS",""],["verification/SHA256SUMS","verification/"]]){
   const lines=get(path).trim().split("\n");
   for(const line of lines){const m=line.match(/^([0-9a-f]{64})  (.+)$/);ck("checksum_index_format:"+path+":"+indexLines,!!m);const rel=prefix+m[2],entry=p.manifest.members.find(x=>x.path===rel);ck("checksum_index_member:"+rel,!!entry&&entry.sha256===m[1]);indexLines++;}
 }
 return{checks,summary:{signatures,packed,cutoff:String(cut),cutoff_exponent:String(BigInt(packed)%128n),initial_instruction_decimal_digits:String(code).length,encoded_actions:digits.length,action_counts:counts,segments:22,cursors:23,natural_fields_losslessly_compared:naturalFields,full_some_states:stateCount,none_states:noneStates,checksum_index_lines:indexLines,terminal:"([], 0)",cursor_bytes:by.get("candidate/row667-cursors.json").bytes,cursor_sha256:by.get("candidate/row667-cursors.json").sha256,cursor_git_blob:by.get("candidate/row667-cursors.json").git_blob}};
}
const parsed=helpers.parseOMA(read("transport.log"));
for(const f of parsed.files){
  const b=fs.readFileSync(path.join(root,"export",f.path));
  if(b.length!==f.bytes||helpers.sha256(b)!==f.sha256||helpers.gitBlob(b)!==f.git_blob)
    throw Error("Archived payload mismatch: "+f.path);
}
const names=["original","pure","composition","adapter","bundle","workflow","pipeline","exporter"];
const frozen=Object.fromEntries(names.map(k=>[k,read("frozen/"+k+".txt")]));
const core=auditRow667Core(parsed,frozen,JSON.parse(read("api/workflow-run.json")),
 JSON.parse(read("api/attempt1-jobs.json")),JSON.parse(read("api/artifacts.json")).artifacts,helpers);
const mathematical=auditRow667Math(parsed);
const manifest=JSON.parse(read("source-attachments.json"));
const repo=path.resolve(root,"../../../../..");
for(const entry of manifest.sources){
 const b=fs.readFileSync(path.join(repo,entry.path));
 if(b.length!==entry.bytes||helpers.sha256(b)!==entry.sha256||helpers.gitBlob(b)!==entry.git_blob)
  throw Error("Attached source mismatch: "+entry.path);
}
console.log(JSON.stringify({status:"passed",payloads:parsed.files.length,
 chunks:parsed.rawChunkRecords,core_checks:core.checks.length,
 mathematical_checks:mathematical.checks.length,core:core.summary,mathematical:mathematical.summary},null,2));
