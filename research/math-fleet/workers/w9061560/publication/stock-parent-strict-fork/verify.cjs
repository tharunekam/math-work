"use strict";
function verifyPositiveFork(info,sha,git) {
 const {job,artifact,log,source,checker,protocol,reference}=info;
 const require=(ok, why)=>{if(!ok)throw Error(why)};
 const run=47723070121, role=146314954786, worker="d37db4bfef7ac02e115ea910ae39ae81a4caa75f", fork="6a859606b064819efe9b5243739e120a7cd291bd", base="7e6b05fc53cddc6821ff9ee689262533ae72e518";
 const file="reductions/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.lean", sourceBlob="f38f52e2d00fa28e8c22e147411c0f9253682de4";
 const prereq="reductions/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.lean", formal="9097e2f90e66d2f6244209cb1c07f7120d17ec53", mathlib="0df444a360eaa60ab8c11dca51a86af692955474", lean="819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
 require(job.run_id===run&&job.id===role&&job.run_attempt===1&&job.head_sha===worker&&job.status==="completed"&&job.conclusion==="success","Original finished job");
 const name="w9061560-h2-partition-reduction-"+worker+"-1";
 require(artifact.workflow_run?.id===run&&artifact.workflow_run.head_sha===worker&&artifact.name===name&&!artifact.expired&&Number.isSafeInteger(artifact.id)&&/^sha256:[a-f0-9]{64}$/.test(artifact.digest),"Original artifact");
 const expectedSteps=["Fetch the exact clean fork for the second check","Verify the source and its canonical prerequisites","Run the original syntax checker on the registered target","Read pinned Formal Conjectures","Install pinned Lean and restore upstream Mathlib build cache","Run unmodified official kernel checker","Require a complete warning-free Lean diagnostic log","Hash receipt files","Archive original checker outputs"];
 require(expectedSteps.every(n=>job.steps.some(x=>x.name===n&&x.conclusion==="success")),"Original checkout, lint, kernel and archive");
 require(git(source)===sourceBlob&&sha(source)==="30e73f503d747c696d60e013b7826cc84886ccba4b4a4b940f4d7fac66eabc9d","Original fork bytes");
 require(git(protocol)==="8f9f02bd575d5ce00572ea04a060df3ff9104710"&&JSON.parse(protocol).head===fork&&JSON.parse(protocol).base===base&&JSON.parse(protocol).files[file].git_blob===sourceBlob,"Original fork manifest");
 require(git(checker)==="6098833f653126b3398d5827a352e3c171291b22"&&checker.includes("print(json.dumps(d, ensure_ascii=False))"),"Original stock checker and exact JSON writer");
 require(git(reference)==="7eddadb5d1b3dbfd538654c1ca841be6cd0f81d2"&&sha(reference)==="8d2011c5112550a7362d89b06b86d77403eaf8ca07d8a0be17434dfeeffd98ee","Already-verified independent receipt");
 const lines=log.split(/\r?\n/).map(s=>s.replace(/^\d{4}-\d{2}-\d{2}T\d\d:\d\d:\d\d(?:\.\d+)?Z /,"").replace(/\x1b\[[0-9;]*m/g,""));
 const look=[worker,base,fork,formal,mathlib,"--network none --read-only --memory=6g --memory-swap=6g","cmd=(bash /repo/tools/check.sh","cat result/verdict.json","SHA256 digest of uploaded artifact zip is "+artifact.digest.slice(7),"Artifact ID "+artifact.id];
 require(look.every(s=>lines.some(l=>l.includes(s))),"Original environment, checkout, process and archive");
 const values=lines.filter(s=>s.startsWith("{")).map(s=>[s,JSON.parse(s)]).filter(([,v])=>v.file===file);
 require(values.length===2,"Original lint and compilation outputs");
 const lint=values.filter(([,v])=>v.verdict===undefined),full=values.filter(([,v])=>v.verdict==="accepted");
 require(lint.length===1&&full.length===1,"Unique accepted verdict");
 const ref=JSON.parse(reference);for(const [,v] of values){
  for(const k of ["ok","file","type","theorem","target","prerequisite","hypotheses","errors"])require(JSON.stringify(ref[k])===JSON.stringify(v[k]),"Signature or premise changed: "+k);
  require(v.ok===true&&v.prerequisite===prereq&&v.hypotheses.length===4&&!v.errors.length,"Clean four-premise reduction");
 }
 const v=full[0][1],raw=full[0][0]+"\n";const am=/^OMA_AUDIT_[a-f0-9]{32}\s*\n'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]\s*$/.exec(v.log.trim());
 require(am&&am[1]===ref.theorem&&am[2].split(",").map(s=>s.trim()).join("|")==="propext|Quot.sound"&&!/:\d+:\d+: (warning|error):/.test(v.log),"Original exact axiom result");
 const times=lines.map(s=>/^check times: .* total=([0-9.]+)$/.exec(s)).filter(Boolean),version=lines.find(s=>s.startsWith("Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit "+lean));
 require(times.length===1&&version,"Original timing and compiler version");
 return {raw,summary:{run,job:role,attempt:1,worker,source_fork:fork,base,source_path:file,source_git:sourceBlob,source_sha256:sha(source),checker_git:git(checker),formal,mathlib,lean:version,command:["bash","/repo/tools/check.sh",file,"/out/verdict.json"],checker_exit:0,axioms:["propext","Quot.sound"],hypotheses:4,seconds:Number(times[0][1]),enforced_limit_bytes:6442450944,log_sha256:sha(log),artifact:artifact.id,artifact_sha256:artifact.digest.slice(7),artifact_bytes:artifact.size_in_bytes,verdict_sha256:sha(raw),verdict_git:git(raw),matched_previous_mac_verdict_git:git(reference),source:"Verbatim original JSON logged by the stock checker and terminated with its source-proven newline; complete original GitHub workflow artifact digest and size separately verified from published metadata."}};
}
module.exports=verifyPositiveFork;
