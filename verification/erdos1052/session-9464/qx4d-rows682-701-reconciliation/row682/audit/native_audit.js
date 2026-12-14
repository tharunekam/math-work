
function auditRow682(data,baseline,api) {
 const checks=[],ck=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(x,y)=>JSON.stringify(canon(x))===JSON.stringify(canon(y));
 const by=new Map(data.complete.map(x=>[x.path,x])),pre=new Map(data.prepared.map(x=>[x.path,x]));
 const txt=p=>{if(!by.has(p))throw Error("Missing "+p);return by.get(p).text;},j=p=>JSON.parse(txt(p));
 const receipt=j("proof/result.json"),prepare=j("prepare-result.json"),prove=j("prove-result.json"),sm=j("proof/source-manifest.json"),gm=j("prepared/source/row682-generated-manifest.json");
 const commands=j("proof/commands.json"),generation=j("generation/commands.json"),rt=j("proof/runtime-manifest.json"),install=j("setup/runtime-install.json");
 const N=gm.segments,ns="E1052SessionQx4d.Row682",mp="lemmas."+ns,run=49238259127,activation="cdcb4f21cbe0a65d0e06c3c783770f45901c3658",source="7168ca0b692014490ba727e20b6c112b398f6fb8";
 const rowModules=[mp+".Cursors",...Array.from({length:N},(_,i)=>mp+".Segment"+String(i).padStart(2,"0")),mp+".Final"];
 const modules=["PureNumericDefault","lemmas.H3ResidualF2f3.Composition","lemmas.H3SegmentedF2f3.Adapter",...rowModules,"Row682Contract"];
 const targets=[...baseline.depTargets,ns+".initial",ns+".cutoff_exact",...Array.from({length:N},(_,i)=>ns+".segment"+String(i).padStart(2,"0")),...["residual_closed","position","accepted","closed"].map(x=>ns+"."+x),...["position_exact","accepted_exact","closed_exact"].map(x=>ns+"Review."+x)];
 ck("original proof API identity/success",api.run.id===run&&api.run.run_attempt===1&&api.run.head_sha===activation&&api.run.conclusion==="success"&&api.run.status==="completed");
 ck("original proof job identity/success",api.job.id===151478266150&&api.job.run_id===run&&api.job.status==="completed"&&api.job.conclusion==="success");
 ck("collector API identity/success",api.collectorRun.id===49241430896&&api.collectorRun.run_attempt===1&&api.collectorRun.head_sha==="4ee14b67040c269e2c681c1589d0f315b5c3441e"&&api.collectorRun.conclusion==="success"&&api.collectorJob.id===151488647959&&api.collectorJob.conclusion==="success");
 ck("bounded actual segment count",Number.isInteger(N)&&N>=22&&N<=32&&N===23&&gm.encoded_actions===704&&gm.segment_fuel===32);
 ck("exact module inventory N+6",modules.length===N+6&&eq(sm.sources.map(x=>x.module),modules));
 ck("exact generated file paths",eq(gm.files.map(x=>x.path),rowModules.map(x=>x.replaceAll(".","/")+".lean")));
 ck("exact target inventory N+23",targets.length===N+23&&eq(sm.axiom_targets,targets));
 ck("preparation provenance",prepare.head===activation&&prepare.run_id===String(run)&&prepare.run_attempt==="1"&&prepare.source_commit===source&&prepare.original_source_commit==="61fa3e91347285df3e135ed9ecc204f34b9a0f56"&&prepare.contract_commit==="844b270e0d825cfff94f09a57b7a5082279b719a");
 ck("preparation never claims proof",prepare.status==="prepared"&&prepare.native_row_proved===false&&prepare.proof_acceptance===false&&prepare.packet===682&&prepare.width===16381&&prepare.exponent===53&&prepare.mode==="ordinary"&&prepare.original_position===504);
 ck("exact native proof provenance",prove.head===activation&&prove.run_id===String(run)&&prove.run_attempt==="1"&&prove.status==="proved"&&prove.native_row_proved===true);
 ck("proper finite-only verdicts",prove.official_stock_accepted===false&&prove.root_problem_proved===false&&prove.publication_performed===false&&receipt.stock_checker_verdict===null&&receipt.upstream_publication===null);
 ck("honest generated source commit null",sm.source_commit===null&&receipt.source_commit===null&&sm.generated_by_control_commit===activation&&sm.original_source_commit===prepare.original_source_commit&&sm.claim_commit===source&&receipt.claim_commit===source);
 ck("original owner credit/provenance",sm.session_id===receipt.session_id&&sm.session_id==="sess-20261214-0559-qx4d"&&sm.scope==="exact-original-row682-only");
 ck("all native commands passed",receipt.status==="passed"&&commands.length===2*N+15&&receipt.commands_total===commands.length&&receipt.commands_passed===commands.length&&prove.commands_passed===commands.length&&prepare.expected_proof_commands===commands.length);
 ck("manifest copies pinned",txt("prepared/source-manifest.json")===txt("proof/source-manifest.json")&&receipt.source_manifest_sha256===by.get("proof/source-manifest.json").sha256&&prepare.source_manifest_sha256===receipt.source_manifest_sha256);
 ck("receipt bound by prove stage",prove.proof_receipt.bytes===by.get("proof/result.json").bytes&&prove.proof_receipt.sha256===by.get("proof/result.json").sha256&&prove.proof_receipt.git_blob===by.get("proof/result.json").git_blob);
 ck("source before after and copied snapshot identical",eq(receipt.sources_before,receipt.sources_after)&&eq(receipt.sources_before,receipt.snapshot_sources_after));
 const pins=[...sm.sources,...sm.inputs];
 ck("exact source/input snapshot inventory",pins.length===N+7&&eq(pins.map(x=>x.path),receipt.sources_before.map(x=>x.path)));
 ck("original frozen source metadata",sm.inputs.length===1&&sm.inputs[0].path==="original/CellOrdinary16381.lean"&&sm.inputs[0].git_blob==="2ed16c11d86d6d6350a059144aa5463797b87e40");
 for(const sourcePin of pins) {
   const snap=receipt.sources_before.find(x=>x.path===sourcePin.path);
   for(const k of ["bytes","sha256","git_blob"])ck(sourcePin.path+" before/after "+k,snap[k]===sourcePin[k]);
   for(const base of ["prepared/source/","proof/project/"]){
     const file=by.get(base+sourcePin.path);ck(base+sourcePin.path+" exact bytes/hash/blob",file&&file.bytes===sourcePin.bytes&&file.sha256===sourcePin.sha256&&file.git_blob===sourcePin.git_blob);
   }
   const p=pre.get("prepared/source/"+sourcePin.path);ck(sourcePin.path+" frozen before verification",p&&p.sha256===sourcePin.sha256&&p.git_blob===sourcePin.git_blob);
   if(sourcePin.module){
     const code=txt("proof/project/"+sourcePin.path);
     const actualImports=[...code.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
     ck(sourcePin.path+" scanner identity",snap.source_audit?.module===sourcePin.module&&snap.source_audit.strict_options_preserved===true&&snap.source_audit.disallowed_tokens.length===0&&eq(actualImports,snap.source_audit.imports));
     ck(sourcePin.path+" no proof shortcuts",!/\b(?:sorry|admit|axiom|native_decide|ofReduceBool|skipKernelTC)\b/.test(code));
     ck(sourcePin.path+" bounded standalone source",sourcePin.bytes<=524288);
   }
 }
 for(const dep of baseline.deps){ck("original unchanged dependency "+dep.git_blob,sm.sources.some(x=>x.bytes===dep.bytes&&x.sha256===dep.sha256&&x.git_blob===dep.git_blob));}
 ck("exact original supplied source",txt("prepared/source/original/CellOrdinary16381.lean")===baseline.original);
 ck("exact independent literal contract",txt("prepared/source/Row682Contract.lean")===baseline.contract&&by.get("prepared/source/Row682Contract.lean").git_blob==="cc08b953f96a8ae7f25a636bc5e2842ba4a4d6ad");
 ck("unchanged independently replayed verifier",txt("proof/verify.py")===baseline.controls.verifier.content&&receipt.runner_sha256===by.get("proof/verify.py").sha256&&by.get("proof/verify.py").git_blob==="c9f4217694fffe739d449530ba513a704cc8c6be");
 ck("exact generator staged",txt("prepared/source/GenerateRow682.lean")===baseline.controls.generator.content);
 ck("exact emitter staged",txt("prepared/source/generate_modules.py")===baseline.controls.emitter.content);
 for(const [name,control]of Object.entries(baseline.controls)){
   if(["contract","collector","reconciler"].includes(name))continue;
   const path="provenance/"+control.path,file=by.get(path);ck("frozen executing control "+name,file&&file.text===control.content&&file.git_blob===control.sha);
   ck("control stage recheck "+name,prepare.controls[control.path]?.git_blob===control.sha&&eq(prepare.controls[control.path],prove.controls[control.path]));
 }
 ck("workflow activation bytes copied",txt("setup/workflow.yml")===baseline.workflow.content&&txt("provenance/.github/workflows/e1052-row682-qx4d.yml")===baseline.workflow.content);
 ck("request activation bytes copied",txt("setup/request.json")===baseline.controls.request.content);
 ck("all git/control/source rechecks",prepare.source_control_git_rechecks==="passed"&&prove.source_control_git_rechecks==="passed"&&eq(prove.controls,prepare.controls));
 ck("all runtime manifest copies",["prepared/runtime-manifest.json","proof/runtime-manifest.json","setup/runtime-manifest.json"].every(p=>by.get(p).sha256===receipt.runtime_manifest_sha256)&&receipt.runtime_manifest_sha256===prepare.runtime_manifest_sha256&&prove.runtime_manifest_sha256===prepare.runtime_manifest_sha256&&install.runtime_manifest_sha256===prepare.runtime_manifest_sha256);
 const runtimeViews=[receipt.runtime_before,receipt.runtime_after,prepare.runtime,prepare.runtime_after,prove.runtime,prove.runtime_after].map(x=>{const y={...x};delete y.checked_utc;return y;});
 ck("six original runtime checks match",runtimeViews.every(x=>eq(x,runtimeViews[0])));
 ck("exact Init-only runtime identity",runtimeViews[0].status==="passed"&&runtimeViews[0].toolchain==="leanprover/lean4:v4.33.1"&&runtimeViews[0].compiler_commit===baseline.fullRuntime.compiler_commit&&runtimeViews[0].release_sha256===baseline.fullRuntime.release_sha256&&runtimeViews[0].files_and_symlinks===3822&&runtimeViews[0].regular_file_bytes===801310301);
 ck("exact release install authenticated",install.status==="passed"&&install.archive_authenticated===true&&install.proof_executed===false&&install.archive_bytes===570405234&&install.archive_sha256===baseline.fullRuntime.release_sha256&&install.expected_sha256===install.archive_sha256&&install.expected_bytes===install.archive_bytes);
 ck("runtime manifest official identity",rt.compiler_commit===baseline.fullRuntime.compiler_commit&&rt.release_sha256===baseline.fullRuntime.release_sha256&&rt.release_url===baseline.fullRuntime.release_url&&rt.toolchain===baseline.fullRuntime.toolchain);
 ck("trimmed runtime inventory exact size",rt.files.length===3822&&new Set(rt.files.map(x=>x.path)).size===3822&&rt.files.filter(x=>x.kind==="file").reduce((a,x)=>a+x.bytes,0)===801310301);
 const official=new Map(baseline.fullRuntime.files.map(x=>[x.path,x]));
 for(const f of rt.files)ck("official retained runtime "+f.path,eq(f,official.get(f.path)));
 for(const [path,sha]of Object.entries(runtimeViews[0].binary_sha256))ck("official executable "+path,official.get(path)?.sha256===sha&&rt.files.find(x=>x.path===path)?.sha256===sha);
 ck("strict fixed resource policy",receipt.memory_mib===3500&&receipt.compile_seconds===300&&receipt.kernel_seconds===300);
 ck("genuine compiler version",receipt.compiler_version===baseline.compilerVersion);
 ck("separate target-module replay semantics",receipt.kernel_replay_semantics===baseline.replaySemantics&&receipt.resource_limit_semantics===baseline.resourceSemantics);
 const sdk=receipt.toolchain_root,strict=[sdk+"/bin/lean","--trust=0","-j1","-DElab.async=false","-DwarningAsError=true","-M3500"];
 const expectedLabels=["compiler-version",...modules.flatMap(x=>["compile-"+x,"kernel-"+x]),"compile-axiom-audit","kernel-axiom-audit"];
 ck("complete exact ordered proof labels",eq(commands.map(x=>x.label),expectedLabels));
 ck("five exact generation labels",generation.length===5&&eq(generation.map(x=>x.label),["prepare-PureNumericDefault","prepare-lemmas.H3ResidualF2f3.Composition","prepare-lemmas.H3SegmentedF2f3.Adapter","untrusted-full-cursor-generation","emit-literal-proof-obligations"]));
 ck("generation receipt copies match",eq(generation,prepare.generation_commands));
 let samplesTotal=0;
 for(const [phase,seq]of [["generation",generation],["proof",commands]]){
  const cwd=phase==="proof"?"/home/runner/work/_temp/result/proof/project":"/home/runner/work/_temp/result/prepared/source";
  const env={LANG:"C.UTF-8",LC_ALL:"C.UTF-8",LEAN_PATH:cwd,PATH:sdk+"/bin:/usr/bin:/bin",TMPDIR:"/home/runner/work/_temp/result/"+phase+"/tmp"};
  if(phase==="generation"){env.LEAN_NUM_THREADS="1";env.MALLOC_ARENA_MAX="1";}
  for(let i=0;i<seq.length;i++){
   const cmd=seq[i],label=phase+" command "+i;
   ck(label+" exact success",cmd.index===i&&cmd.status==="passed"&&cmd.exit_code===0&&cmd.failure_reason===null);
   ck(label+" isolated environment",cmd.cwd===cwd&&eq(cmd.environment,env));
   ck(label+" bounded limits",cmd.rss_limit_mib===3500&&cmd.rss_sampling_seconds===0.2&&cmd.timeout_seconds===(phase==="proof"&&i===0?30:300)&&Number.isFinite(cmd.elapsed_seconds)&&cmd.elapsed_seconds>=0&&cmd.elapsed_seconds<cmd.timeout_seconds&&cmd.peak_sampled_group_rss_bytes<=3500*1024*1024);
   for(const k of ["stdout","stderr","resources"]){const f=by.get(phase+"/"+cmd[k].path);ck(label+" "+k+" exact binding",f&&f.bytes===cmd[k].bytes&&f.sha256===cmd[k].sha256);}
   const samples=txt(phase+"/"+cmd.resources.path).trim().split("\n").filter(Boolean).map(JSON.parse);samplesTotal+=samples.length;
   ck(label+" actual RSS max and chronology",samples.length>0&&Math.max(...samples.map(x=>x.rss_bytes))===cmd.peak_sampled_group_rss_bytes&&samples.every((x,k)=>Number.isInteger(x.rss_bytes)&&x.rss_bytes>=0&&x.rss_bytes<=3500*1024*1024&&Number.isFinite(x.elapsed_seconds)&&x.elapsed_seconds>=0&&x.elapsed_seconds<=cmd.elapsed_seconds&&(!k||x.elapsed_seconds>=samples[k-1].elapsed_seconds)&&Array.isArray(x.pids)&&x.pids.every(p=>Number.isInteger(p)&&p>0)));
   ck(label+" empty stderr",txt(phase+"/"+cmd.stderr.path)==="");
   ck(label+" wall-clock timestamps",Date.parse(cmd.started_utc)<=Date.parse(cmd.finished_utc)&&(!i||Date.parse(seq[i-1].finished_utc)<=Date.parse(cmd.started_utc)));
   const out=txt(phase+"/"+cmd.stdout.path);
   if(phase==="proof"){
    if(i===0){ck("version exact argv and stdout",eq(cmd.argv,[sdk+"/bin/lean","--version"])&&out.trim()===receipt.compiler_version);}
    else{
     const audit=i>=commands.length-2,module=audit?"VerificationAxiomAudit":modules[Math.floor((i-1)/2)],compile=i%2===1,stem=module.replaceAll(".","/");
     ck(label+" exact strict argv",eq(cmd.argv,compile?[...strict,"-o",stem+".olean",stem+".lean"]:[sdk+"/bin/leanchecker","--verbose",module]));
     ck(label+" expected raw diagnostics",compile?(audit||out===""):out.trim()==="replaying "+module);
    }
   }else if(i<3){
    const stem=modules[i].replaceAll(".","/");ck(label+" original strict bootstrap",eq(cmd.argv,[...strict,"-o",stem+".olean",stem+".lean"])&&out==="");
   }else if(i===3)ck(label+" exact generator",eq(cmd.argv,[...strict,"--run","GenerateRow682.lean"]));
   else ck(label+" exact isolated emitter",cmd.argv.length===3&&cmd.argv[0]==="/usr/bin/python3"&&cmd.argv[1]==="-I"&&cmd.argv[2]===cwd+"/generate_modules.py");
  }
 }
 const auditOut=txt("proof/"+commands.at(-2).stdout.path);
 const reports=auditOut.trimEnd().split("\n").map(line=>{const m=line.match(/^'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)$/);if(!m)throw Error("Invalid axiom stdout");return{declaration:m[1],axioms:m[2]?m[2].split(", "):[]};});
 ck("all exact raw named reports",eq(reports.map(x=>x.declaration),targets)&&eq(reports,receipt.axiom_reports)&&reports.length===prepare.axiom_reports_expected&&reports.length===prove.axiom_reports);
 for(const r of reports)ck("allowed standard axioms "+r.declaration,r.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
 const auditSource=by.get("proof/project/VerificationAxiomAudit.lean");
 ck("audit source exact imports and declarations",auditSource.text===modules.map(x=>"import "+x+"\n").join("")+"\n"+targets.map(x=>"#print axioms "+x+"\n").join(""));
 ck("audit source exact pin",receipt.axiom_audit_source.sha256===auditSource.sha256&&receipt.axiom_audit_source.bytes===auditSource.bytes&&receipt.axiom_audit_source.git_blob===auditSource.git_blob);
 const native=new Map(data.completeNative.map(x=>[x.path,x]));
 ck("exact native object count",receipt.objects.length===N+7&&native.size===N+10);
 ck("all expected proof native objects",eq(receipt.objects.map(x=>x.path).sort(),[...modules,"VerificationAxiomAudit"].map(x=>x.replaceAll(".","/")+".olean").sort()));
 for(const o of receipt.objects){const n=native.get("proof/project/"+o.path);ck("native object index "+o.path,n&&n.bytes===o.bytes&&n.sha256===o.sha256&&n.reason==="native_object_retained_in_complete_artifact");}
 const rec=api.reconciliation,acq=api.acquisition;
 ck("collector actual provenance and native verdict",rec.activation===activation&&rec.run_id===run&&rec.attempt===1&&rec.job_id===151478266150&&rec.authentication_status==="passed"&&rec.native_row_verified===true&&rec.proof_outcome==="PROVED_EXACT_ROW_682"&&acq.authentication_succeeded===true&&acq.native_row_verified===true&&acq.success===true);
 ck("collector is evidence-only",rec.collector_executes_Lean===false&&rec.collector_writes_Git===false&&rec.registered_H3_proved===false&&rec.root_proved===false&&rec.runtime_binary_bodies_independently_hashed_by_collector===false&&acq.lean_rerun===false&&acq.git_writes===false);
 ck("collector execution binding",eq(acq.execution,{GITHUB_REPOSITORY:"tharunekam/math-work",GITHUB_RUN_ATTEMPT:"1",GITHUB_RUN_ID:"49241430896",GITHUB_SHA:"4ee14b67040c269e2c681c1589d0f315b5c3441e"}));
 ck("collector native module/report counts",rec.actual_segments===N&&rec.source_modules===modules.length&&rec.proof_commands===commands.length&&rec.named_axiom_reports===reports.length&&rec.native_object_report_bodies_authenticated===receipt.objects.length);
 for(const stage of ["prepared","complete"]){
  const a=rec.artifacts[stage],apiArtifact=api.artifacts.find(x=>x.id===a.id);
  ck("collector "+stage+" original artifact API",apiArtifact&&apiArtifact.name===a.name&&apiArtifact.size_in_bytes===a.actual_zip.bytes&&apiArtifact.digest==="sha256:"+a.actual_zip.sha256&&apiArtifact.workflow_run.head_sha===activation&&apiArtifact.workflow_run.id===run);
  ck("collector "+stage+" exact transport",eq(a.export,data.envelopes[stage])&&a.all_member_bodies_independently_hashed===true);
  ck("collector "+stage+" native member bindings",eq(a.native_parts,data[stage+"Native"].map(({path,bytes,sha256})=>({path,bytes,sha256}))));
 }
 let preparedDifferences=[];
 for(const [path,f]of pre){const final=by.get(path);ck("prepared file retained "+path,!!final);if(f.sha256!==final.sha256)preparedDifferences.push(path);}
 ck("prepared snapshot all data immutable except expanded outer sums",eq(preparedDifferences,["SHA256SUMS"]));
 return {status:"PASS",checks,N,modules,targetNames:targets,metrics:{resource_samples:samplesTotal,peak_proof_process_group_rss_bytes:Math.max(...commands.map(x=>x.peak_sampled_group_rss_bytes)),longest_proof_command_seconds:Math.max(...commands.map(x=>x.elapsed_seconds)),sum_proof_command_seconds:commands.reduce((s,x)=>s+x.elapsed_seconds,0)},proofReceipt:by.get("proof/result.json"),sourceManifest:sm,generatedManifest:gm};
}
