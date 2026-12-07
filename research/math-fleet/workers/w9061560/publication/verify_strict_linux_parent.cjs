"use strict";
function checkedLinuxWorker(log,job,artifact,source,checker,protocol,hash,git) {
  function require(ok, reason) { if (!ok) throw Error(reason); }
  const run=47722837116, expectedJob=146314220052, attempt=1;
  const worker="356e76327e560b2d286dc61fbe8e9fafa670cce7", base="7e6b05fc53cddc6821ff9ee689262533ae72e518";
  const file="reductions/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.lean";
  const parent="reductions/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.lean";
  const theorem="OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.main";
  const target="OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4";
  const sourceBlob="f38f52e2d00fa28e8c22e147411c0f9253682de4",manifestBlob="7529f8db9bb42684c429321310d3853fc1e5a4b4";
  const stdChecker="6098833f653126b3398d5827a352e3c171291b22",formal="9097e2f90e66d2f6244209cb1c07f7120d17ec53";
  const mathlib="0df444a360eaa60ab8c11dca51a86af692955474",lean="819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
  require(job.id===expectedJob && job.run_id===run && job.status==="completed" && job.conclusion==="success", "Original Linux worker must succeed");
  require(job.name==="Stock checker for reduction" && job.run_attempt===attempt && job.head_sha===worker, "Original Linux role and attempt");
  require(git(source)===sourceBlob && hash(source)==="30e73f503d747c696d60e013b7826cc84886ccba4b4a4b940f4d7fac66eabc9d" && git(checker)===stdChecker && checker.includes('print(json.dumps(d, ensure_ascii=False))'), "Exact input and original JSON writer");
  require(git(protocol)===manifestBlob && protocol.includes(sourceBlob) && protocol.includes(base), "Original immutable worker manifest");
  const steps=["Verify the source and its canonical prerequisites","Run the original syntax checker on the registered target","Read pinned Formal Conjectures","Install pinned Lean and restore upstream Mathlib build cache","Run unmodified official kernel checker","Require a complete warning-free Lean diagnostic log","Hash receipt files","Archive original checker outputs"];
  require(steps.every(s=>job.steps.some(x=>x.name===s && x.conclusion==="success")), "Every original stock and receipt stage");
  require(artifact.name==="w9061560-h2-partition-reduction-"+worker+"-1" && artifact.workflow_run.id===run && artifact.workflow_run.head_sha===worker && !artifact.expired && /^sha256:[0-9a-f]{64}$/.test(artifact.digest), "Unique original archive");
  const raw=log.split(/\r?\n/).map(s=>s.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z /,""));
  const lines=raw.map(s=>s.replace(/\u001b\[[0-9;]*m/g,""));
  const required=[worker,base,formal,mathlib,"--network none --read-only --memory=6g --memory-swap=6g","cmd=(bash /repo/tools/check.sh", "cat result/verdict.json","SHA256 digest of uploaded artifact zip is "+artifact.digest.slice(7),"Artifact ID "+artifact.id];
  require(required.every(substr=>lines.some(s=>s.includes(substr))), "Actual annotated stock invocation and archive");
  const rec=raw.filter(s=>s.startsWith("{")).map(s=>[s,JSON.parse(s)]);
  const a=rec.filter(([,v])=>v.file===file && v.verdict!==undefined), b=rec.filter(([,v])=>v.file===file && v.verdict===undefined);
  require(a.length===1 && b.length===1,"Independent syntax and kernel outputs");
  for(const [,v] of [...a,...b])require(v.ok===true && v.type==="reduction" && v.theorem===theorem && v.target===target && v.prerequisite===parent && v.errors.length===0 && v.hypotheses.length===4,"Original declaration and prerequisite");
  const [vraw,v]=a[0];
  require(v.verdict==="accepted" && v.log.length<6000 && !/:\d+:\d+: (warning|error):/.test(v.log),"Complete warning-free original verdict");
  const m=/^OMA_AUDIT_[a-f0-9]{32}\s*\n'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]\s*$/.exec(v.log.trim());
  require(m && m[1]===theorem,"Genuine original axiom marker and theorem");
  const axioms=m[2].split(",").map(a=>a.trim());
  require(axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)),"Unapproved axiom");
  const version=lines.find(s=>s.startsWith("Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit "+lean));
  const times=lines.map(s=>/^check times: .* total=([0-9.]+)$/.exec(s)).filter(Boolean);
  require(version && times.length===1,"Original Lean version and checker duration");
  const bytes=vraw+"\n";
  return{verdict_bytes:bytes,receipt:{
    file,type:"reduction",theorem,target,worker_commit:worker,base,fork_head:null,source_worker_commit:worker,source_manifest_blob:manifestBlob,
    platform_role:"worker",execution_platform:"ubuntu-24.04 with Linux Docker",git_blob:sourceBlob,source_sha256:hash(source),source_bytes:9731,checker_exit:0,axioms,lean:version,
    workflow_run:run,workflow_attempt:attempt,job:job.id,artifact:artifact.id,artifact_name:artifact.name,artifact_sha256:artifact.digest.slice(7),
    original_artifact_bytes:artifact.size_in_bytes,original_log_sha256:hash(log),verdict_sha256:hash(bytes),verdict_git_blob:git(bytes),enforced_memory_limit_bytes:6442450944,
    observed_rusage_children_maxrss_bytes:null,wall_seconds:Number(times[0][1]),command:["bash","/repo/tools/check.sh",file,"/out/verdict.json"],formal_commit:formal,mathlib_commit:mathlib,
    recovery_method:"Original stock stdout and exact terminal LF of the source-bound JSON writer; total duration from original stock timing output."
  }};
}
module.exports=checkedLinuxWorker;
