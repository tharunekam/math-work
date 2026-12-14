
function auditNative(packet, expected, baseline, api) {
 const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const ex=packet.exports,by=new Map(ex.map(x=>[x.path,x])),json=path=>JSON.parse(by.get(path).text);
 const result=json("verification/result.json"),pipeline=json("pipeline-result.json"),sm=json("verification/source-manifest.json"),gm=json("candidate/row723-generated-manifest.json");
 const commands=json("verification/commands.json"),generation=json("generation/commands.json"),rt=json("verification/runtime-manifest.json"),invocation=json("verifier-command.json");
 const N=gm.segments,ns="E1052Session9464.Row723",mp="lemmas.E1052Session9464.Row723";
 ck("actual segments bounded",Number.isInteger(N)&&N>=27&&N<=256&&gm.max_segments===256&&gm.segment_fuel===32);
 const rowModules=[mp+".Cursors",...Array.from({length:N},(_,i)=>mp+".Segment"+String(i).padStart(2,"0")),mp+".Final"];
 const modules=["PureNumericDefault","lemmas.H3ResidualF2f3.Composition","lemmas.H3SegmentedF2f3.Adapter",...rowModules,"review.Row723Contract"];
 const targetNames=[...baseline.depTargets,ns+".initial",ns+".cutoff_exact",...Array.from({length:N},(_,i)=>ns+".segment"+String(i).padStart(2,"0")),...["residual_closed","position","accepted","closed"].map(x=>ns+"."+x),...["position_exact","accepted_exact","closed_exact"].map(x=>ns+"Review."+x)];
 const expectedLabels=["compiler-version",...modules.flatMap(x=>["compile-"+x,"kernel-"+x]),"compile-axiom-audit","kernel-axiom-audit"];
 ck("API run identity",api.run.id===expected.run&&api.run.run_attempt===1&&api.run.head_sha===expected.activation);
 ck("API row job success",api.job.id===expected.job&&api.job.run_id===expected.run&&api.job.name==="Original packet 723"&&api.job.status==="completed"&&api.job.conclusion==="success");
 ck("export activation context",packet.complete.context.GITHUB_SHA===expected.activation&&packet.complete.context.GITHUB_RUN_ID===String(expected.run)&&packet.complete.context.GITHUB_RUN_ATTEMPT==="1"&&packet.complete.context.row===723&&packet.complete.context.session_id==="sess-20261214-0558-9464");
 ck("artifact export binding",String(api.artifact.id)===packet.complete.context.artifact_id&&String(api.artifact.digest).replace(/^sha256:/,"")===packet.complete.context.artifact_digest);
 ck("only row723 accepted",pipeline.status==="passed"&&pipeline.packet===723&&pipeline.exact_original_row_accepted===723&&pipeline.input_commit===expected.activation&&packet.complete.context.pipeline_status==="passed");
 ck("pipeline honest scope",pipeline.stock_checker_verdict===null&&pipeline.upstream_publication===null);
 ck("source provenance null",result.source_commit===null&&sm.source_commit===null&&sm.generation_input_commit===expected.activation&&sm.original_source_commit==="61fa3e91347285df3e135ed9ecc204f34b9a0f56");
 ck("correct claimed session",result.session_id===sm.session_id&&sm.session_id==="sess-20261214-0558-9464"&&result.claim_commit===sm.claim_commit&&sm.claim_commit==="0ca4b287d8c8206ba5a4d4104fc78fab18f0b4b3");
 ck("correct original source reference",sm.inputs.length===1&&sm.inputs[0].path==="original/CellSixHoles7517.lean"&&sm.inputs[0].git_blob===expected.original.original_blob&&sm.inputs[0].sha256===expected.original.original_sha256);
 ck("exact dynamic modules N+6",modules.length===N+6&&eq(sm.sources.map(x=>x.module),modules));
 ck("exact targets N+23",targetNames.length===N+23&&eq(sm.axiom_targets,targetNames));
 ck("exact generated row module paths",eq(gm.files.map(x=>x.path),rowModules.map(x=>x.replaceAll(".","/")+".lean")));
 ck("receipt complete counts",commands.length===2*N+15&&result.commands_total===commands.length&&result.commands_passed===commands.length&&pipeline.commands_total===commands.length&&pipeline.commands_passed===commands.length);
 ck("native receipt passed",result.status==="passed"&&result.stock_checker_verdict===null&&result.upstream_publication===null);
 ck("69 or dynamic exact command labels",eq(commands.map(x=>x.label),expectedLabels));
 ck("source manifest exact exported copy",by.get("candidate/source-manifest.json").text===by.get("verification/source-manifest.json").text);
 ck("source manifest pinned",result.source_manifest_sha256===by.get("verification/source-manifest.json").sha256&&pipeline.generated_source_manifest.sha256===result.source_manifest_sha256);
 ck("runtime manifest pinned",result.runtime_manifest_sha256===by.get("verification/runtime-manifest.json").sha256&&pipeline.runtime_manifest_sha256===result.runtime_manifest_sha256);
 ck("frozen native verifier bytes",by.get("verification/verify.py").text===baseline.verifier&&result.runner_sha256===by.get("verification/verify.py").sha256);
 ck("source before after snapshot identity",eq(result.sources_before,result.sources_after)&&eq(result.sources_before,result.snapshot_sources_after));
 ck("source snapshot N+7 including original",result.sources_before.length===N+7);
 const sourcePins=[...sm.sources,...sm.inputs];
 ck("source snapshots complete exact paths",eq(sourcePins.map(x=>x.path),result.sources_before.map(x=>x.path)));
 for(const source of sourcePins){
  const before=result.sources_before.find(x=>x.path===source.path);
  for(const key of ["bytes","sha256","git_blob"])ck(source.path+" snapshot "+key,before[key]===source[key]);
  for(const base of ["candidate/","verification/project/"]){const file=by.get(base+source.path);ck(base+source.path+" full source identity",file&&file.bytes===source.bytes&&file.sha256===source.sha256&&file.git_blob===source.git_blob);}
  if(source.module){ck(source.path+" strict source audit",before.source_audit?.module===source.module&&before.source_audit.strict_options_preserved===true&&before.source_audit.disallowed_tokens.length===0);const imports=[...by.get("candidate/"+source.path).text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);ck(source.path+" actual imports match",eq(imports,before.source_audit.imports));}
 }
 for(const dep of baseline.deps){const source=sm.sources.find(x=>x.git_blob===dep.git_blob);ck("unchanged dependency "+dep.git_blob,source&&source.bytes===dep.bytes&&source.sha256===dep.sha256);}
 ck("frozen generator bytes",by.get("generation/project/GenerateRow723.lean").text===baseline.generator);
 ck("frozen emitter bytes",by.get("candidate/emit_row723.py").text===baseline.emitter);
 ck("frozen independent contract bytes",by.get("candidate/review/Row723Contract.lean").text===baseline.contract);
 ck("original independent literal file",by.get("candidate/original/CellSixHoles7517.lean").text===baseline.original);
 const rb={...result.runtime_before},ra={...result.runtime_after};delete rb.checked_utc;delete ra.checked_utc;
 ck("runtime identity before after",eq(rb,ra));ck("official full runtime snapshot",eq(rb,baseline.runtime));
 ck("official runtime complete inventory",rt.files.length===17505&&new Set(rt.files.map(x=>x.path)).size===17505&&rt.files.filter(x=>x.kind==="file").reduce((n,x)=>n+x.bytes,0)===3037354159);
 for(const[path,hash]of Object.entries(rb.binary_sha256))ck("official binary "+path,rt.files.find(x=>x.path===path)?.sha256===hash);
 ck("same official runtime manifest",by.get("verification/runtime-manifest.json").sha256===baseline.runtimeManifestHash);
 ck("exact memory/time limits",result.memory_mib===3500&&result.compile_seconds===300&&result.kernel_seconds===300);
 ck("target-module replay semantics unchanged",result.kernel_replay_semantics===baseline.replaySemantics);
 ck("process-group resource semantics unchanged",result.resource_limit_semantics===baseline.resourceSemantics);
 ck("compiler version exact",result.compiler_version===baseline.compilerVersion);
 const toolchain=result.toolchain_root,strict=[toolchain+"/bin/lean","--trust=0","-j1","-DElab.async=false","-DwarningAsError=true","-M3500"];
 const expGenLabels=["untrusted-bootstrap-PureNumericDefault","untrusted-bootstrap-lemmas.H3ResidualF2f3.Composition","untrusted-bootstrap-lemmas.H3SegmentedF2f3.Adapter","untrusted-native-cursor-generator","untrusted-python-literal-emitter"];
 ck("exact5 generation commands",generation.length===5&&eq(generation.map(x=>x.label),expGenLabels));
 let resourceSamples=0;
 for(const[phase,seq]of [["generation",generation],["verification",commands]]){
  for(let i=0;i<seq.length;i++){
   const cmd=seq[i];ck(phase+" "+i+" index success",cmd.index===i&&cmd.status==="passed"&&cmd.exit_code===0&&cmd.failure_reason===null);
   ck(phase+" "+i+" limits",cmd.rss_limit_mib===3500&&cmd.rss_sampling_seconds===0.2&&cmd.timeout_seconds===(phase==="verification"&&i===0?30:300)&&cmd.elapsed_seconds>=0&&cmd.elapsed_seconds<cmd.timeout_seconds&&cmd.peak_sampled_group_rss_bytes<=3500*1024*1024);
   ck(phase+" "+i+" isolated cwd/environment",cmd.cwd.endsWith("/results/row-723/"+phase+"/project")&&cmd.environment.LEAN_PATH===cmd.cwd&&cmd.environment.PATH===toolchain+"/bin:/usr/bin:/bin"&&cmd.environment.TMPDIR.endsWith("/results/row-723/"+phase+"/tmp")&&cmd.environment.LANG==="C.UTF-8"&&cmd.environment.LC_ALL==="C.UTF-8"&&Object.keys(cmd.environment).length===5);
   for(const key of ["stdout","stderr","resources"]){const pin=cmd[key],file=by.get(phase+"/"+pin.path);ck(phase+" "+i+" "+key+" raw identity",file&&file.bytes===pin.bytes&&file.sha256===pin.sha256);}
   const samples=by.get(phase+"/"+cmd.resources.path).text.trim().split("\n").filter(Boolean).map(JSON.parse);resourceSamples+=samples.length;
   ck(phase+" "+i+" sampled RSS",samples.length>0&&Math.max(...samples.map(x=>x.rss_bytes))===cmd.peak_sampled_group_rss_bytes&&samples.every(x=>x.rss_bytes>=0&&x.rss_bytes<=3500*1024*1024&&x.elapsed_seconds>=0&&Array.isArray(x.pids)));
   ck(phase+" "+i+" no stderr",by.get(phase+"/"+cmd.stderr.path).text==="");
   if(phase==="verification"){
    if(i===0){ck("version argv",eq(cmd.argv,[toolchain+"/bin/lean","--version"]));ck("version raw stdout",by.get(phase+"/"+cmd.stdout.path).text.trim()===result.compiler_version);}
    else{
     const audit=i>=commands.length-2,module=audit?"VerificationAxiomAudit":modules[Math.floor((i-1)/2)],compile=i%2===1;
     if(compile){const stem=module.replaceAll(".","/");ck("compile argv "+module,eq(cmd.argv,[...strict,"-o",stem+".olean",stem+".lean"]));if(!audit)ck("compile quiet "+module,by.get(phase+"/"+cmd.stdout.path).text==="");}
     else{ck("native replay argv "+module,eq(cmd.argv,[toolchain+"/bin/leanchecker","--verbose",module]));ck("native replay actual target "+module,by.get(phase+"/"+cmd.stdout.path).text.trim()==="replaying "+module);}
    }
   }else if(i<3){const stem=modules[i].replaceAll(".","/");ck("generation bootstrap argv "+i,eq(cmd.argv,[...strict,"-o",stem+".olean",stem+".lean"]));ck("generation bootstrap quiet "+i,by.get(phase+"/"+cmd.stdout.path).text==="");}
   else if(i===3)ck("generation exact generator argv",eq(cmd.argv,[...strict,"--run","GenerateRow723.lean"]));
   else ck("generation exact emitter argv",cmd.argv.length===3&&cmd.argv[1]==="-I"&&cmd.argv[0].endsWith("/python3")&&cmd.argv[2].endsWith("/results/row-723/candidate/emit_row723.py"));
  }
 }
 const auditCmd=commands.at(-2),auditOut=by.get("verification/"+auditCmd.stdout.path).text;
 const reports=auditOut.trimEnd().split("\n").map(line=>{const m=line.match(/^'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)$/);if(!m)throw Error("Unparsed axiom line");return{declaration:m[1],axioms:m[2]?m[2].split(", "):[]};});
 ck("complete raw N+23 axiom reports",eq(reports.map(x=>x.declaration),targetNames));
 ck("raw reports match native receipt",eq(reports,result.axiom_reports));ck("raw reports match pipeline receipt",eq(reports,pipeline.axiom_reports));
 for(const report of reports)ck("standard-only "+report.declaration,report.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
 const auditSource=by.get("verification/project/VerificationAxiomAudit.lean");
 ck("exact audit source imports/targets",auditSource.text===modules.map(x=>"import "+x+"\n").join("")+"\n"+targetNames.map(x=>"#print axioms "+x+"\n").join(""));
 ck("audit source pins",result.axiom_audit_source.bytes===auditSource.bytes&&result.axiom_audit_source.sha256===auditSource.sha256&&result.axiom_audit_source.git_blob===auditSource.git_blob);
 const indexBy=new Map(packet.index.members.map(x=>[x.path,x]));ck("N+7 checked native objects",result.objects.length===N+7);
 for(const object of result.objects){const indexed=indexBy.get("verification/project/"+object.path);ck("native indexed object "+object.path,indexed&&indexed.emitted===false&&indexed.reason==="native_object_in_artifact"&&indexed.sha256===object.sha256&&indexed.bytes===object.bytes);}
 ck("N+10 native-only indexed set",packet.index.members.filter(x=>x.emitted===false).length===N+10&&packet.index.members.filter(x=>x.emitted===false).every(x=>x.reason==="native_object_in_artifact"));
 for(const path of ["SHA256SUMS","verification/SHA256SUMS"]){const base=path.startsWith("verification/")?"verification/":"",lines=by.get(path).text.trimEnd().split("\n"),rows=lines.map(x=>{const m=x.match(/^([a-f0-9]{64})  ([^\r\n]+)$/);if(!m)throw Error("Malformed checksum");return{sha:m[1],path:base+m[2]};});ck(path+" complete membership",eq(rows.map(x=>x.path).sort(),packet.index.members.filter(x=>x.path.startsWith(base)&&!x.path.endsWith("SHA256SUMS")).map(x=>x.path).sort()));for(const row of rows)ck(path+" "+row.path,indexBy.get(row.path)?.sha256===row.sha);}
 ck("outer verifier process successful",invocation.exit_code===0&&by.get("verifier.stderr").text==="");
 return {checks,N,modules,targetNames,result,pipeline,sourceManifest:sm,generatedManifest:gm,commands,generation,metrics:{resource_samples:resourceSamples,peak_proof_group_rss_bytes:Math.max(...commands.map(x=>x.peak_sampled_group_rss_bytes)),longest_proof_command_seconds:Math.max(...commands.map(x=>x.elapsed_seconds)),total_proof_command_seconds:commands.reduce((n,x)=>n+x.elapsed_seconds,0)},status:"PASS"};
}
