"use strict";
function checkedOriginalLog(log,job,artifact,custody,source,checker,hash,git) {
 const check=(ok,fail)=>{if(!ok)throw Error(fail)};
 const inputs={worker:["356e76327e560b2d286dc61fbe8e9fafa670cce7","7529f8db9bb42684c429321310d3853fc1e5a4b4"],"clean-fork":["d37db4bfef7ac02e115ea910ae39ae81a4caa75f","8f9f02bd575d5ce00572ea04a060df3ff9104710"]};
 const original="d964ee19f39cf4f0da8e3fe67bdb394bf3b96400";
 const executions={
  146471506737:["clean-fork",47772349878,original,1],
  146471507180:["worker",47772349878,original,1],
  146566021865:["worker",47772349878,original,2],
  146568855440:["worker",47801620736,"ef7339dbebdf8060c7fe0c06126a9083fc27113f",1]
 };
 const execution=executions[job.id];check(execution&&execution[0]===custody,"Unrelated original role");
 const [sourceCommit,manifest]=inputs[custody],id=job.id,[,run,workflow,attempt]=execution,base="7e6b05fc53cddc6821ff9ee689262533ae72e518",fork="6a859606b064819efe9b5243739e120a7cd291bd";
 const filename="reductions/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.lean",sourceBlob="f38f52e2d00fa28e8c22e147411c0f9253682de4",checkerBlob="6098833f653126b3398d5827a352e3c171291b22";
 const target="OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4",theorem="OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.main",parent="reductions/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.lean";
 check(git(checker)===checkerBlob&&checker.includes('print(json.dumps(d, ensure_ascii=False))')&&git(source)===sourceBlob,"Original source or JSON writer");
 check(job.id===id&&job.run_id===run&&job.name==="Original checker on the "+custody+" reduction"&&job.status==="completed"&&job.conclusion==="success","Original independent role did not pass");
 const mandatory=["Verify the source and its canonical prerequisites","Bind the exact parent bytes and the independent fork read","Run the original syntax checker on the registered target","Install pinned Lean and restore upstream Mathlib build cache","Run the unmodified official kernel checker on macOS","Require a complete warning-free Lean diagnostic log","Hash receipt files","Archive original checker outputs"];
 check(mandatory.every(name=>job.steps.some(s=>s.name===name&&s.conclusion==="success")),"Required original step did not pass");
 check(artifact.workflow_run.id===run&&artifact.workflow_run.head_sha===workflow&&artifact.name==="w9061560-parent-macos-"+custody+"-"+workflow+"-"+attempt&&!artifact.expired&&/^sha256:[0-9a-f]{64}$/.test(artifact.digest)&&artifact.size_in_bytes>0,"Unrelated original artifact");
 const lines=log.split(/\r?\n/).map(s=>s.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z /,""));
 for(const pin of [sourceCommit,manifest,base,workflow,"819816b2e0a3bf405af45ae5c7af2491d8f5bee6"])check(lines.some(x=>x.includes(pin)),"Missing original revision "+pin);
 if(custody==="clean-fork")check(lines.some(x=>x.includes(fork)),"No original fork checkout");
 check(lines.some(x=>x.includes("cat result/verdict.json"))&&lines.some(x=>x.includes("SHA256 digest of uploaded artifact zip is "+artifact.digest.slice(7)))&&lines.some(x=>x.includes("Artifact ID "+artifact.id)),"Original log and artifact association");
 const json=lines.filter(s=>s.startsWith("{")).map(raw=>[raw,JSON.parse(raw)]);
 const vrows=json.filter(([,o])=>o.file===filename&&o.verdict!==undefined),lrows=json.filter(([,o])=>o.file===filename&&o.verdict===undefined),rs=json.filter(([,o])=>o.platform_system==="Darwin");
 check(vrows.length===1&&lrows.length===1&&rs.length===1,"Missing or repeated original records");
 const [exactJson,v]=vrows[0],[,lint]=lrows[0],[,r]=rs[0];
 for(const z of [v,lint])check(z.file===filename&&z.type==="reduction"&&z.theorem===theorem&&z.target===target&&z.prerequisite===parent&&z.ok===true&&z.errors.length===0&&z.hypotheses.length===4,"Original target or lint");
 check(v.verdict==="accepted"&&v.log.length<6000&&!/:\d+:\d+: (warning|error):/.test(v.log),"Original stock diagnostics");
 const m=/^OMA_AUDIT_[a-f0-9]{32}\s*\n'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]\s*$/.exec(v.log.trim());
 check(m&&m[1]===theorem,"Original audited theorem");
 const axioms=m[2].split(",").map(x=>x.trim());check(axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)),"Nonstandard dependency");
 check(r.machine==="x86_64"&&r.exit_status===0&&r.outer_timeout_reached===false&&r.enforced_memory_limit_bytes===null&&r.rusage_children_maxrss_raw>0&&r.wall_seconds>0&&r.checker_worktree_blob_after===checkerBlob&&r.source_worktree_blob_after===sourceBlob&&r.formal_commit_after==="9097e2f90e66d2f6244209cb1c07f7120d17ec53"&&r.mathlib_commit_after==="0df444a360eaa60ab8c11dca51a86af692955474","Actual checker execution");
 check(JSON.stringify(r.command)===JSON.stringify(["bash",r.cwd+"/tools/check.sh",filename,r.cwd.slice(0,-9)+"result/verdict.json"])&&r.cwd.endsWith("/canonical"),"Original command");
 const bytes=exactJson+"\n",version=lines.find(l=>l.startsWith("Lean (version 4.33.1,")&&l.includes("819816b2e0a3bf405af45ae5c7af2491d8f5bee6"));
 check(version,"Original compiler version");return {verdict_bytes:bytes,receipt:{
 file:filename,type:"reduction",theorem,target,worker_commit:workflow,base,fork_head:custody==="clean-fork"?fork:null,
 source_worker_commit:sourceCommit,source_manifest_blob:manifest,platform_role:custody,execution_platform:"macos-15-intel",git_blob:sourceBlob,
 source_sha256:hash(source),source_bytes:9731,checker_exit:0,axioms,lean:version,workflow_run:run,workflow_attempt:attempt,job:id,
 artifact:artifact.id,artifact_name:artifact.name,artifact_sha256:artifact.digest.slice(7),original_artifact_bytes:artifact.size_in_bytes,
 original_log_sha256:hash(log),verdict_sha256:hash(bytes),verdict_git_blob:git(bytes),
 enforced_memory_limit_bytes:null,observed_rusage_children_maxrss_bytes:r.rusage_children_maxrss_raw,wall_seconds:r.wall_seconds,
 command:r.command,formal_commit:r.formal_commit_after,mathlib_commit:r.mathlib_commit_after,
 recovery_method:"Original cat output; terminal LF is supplied by the source-bound JSON writer. Independent ZIP replay is a separately archived check."
 }};
}
module.exports=checkedOriginalLog;
