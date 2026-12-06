// Attest upload provenance before constructing the thirteen-bundle release.
// Run: node preflight_nine_ten.mjs candidate-pins.json > nine-ten-checked-release.json.tmp
// Only rename the temporary file after exit 0. assemble_nine_ten.py independently
// checks the downloaded ZIP bytes and internal source/object checksums.
import {execFileSync} from "node:child_process";
import {readFileSync} from "node:fs";
const REPO = "tharunekam/math-work";
const REQUIRED = ["w50-realized-six-geometry","w50-early-six-objects","six-index-deps","six-index-shard-0","six-index-shard-1","six-index-shard-2","six-index-shard-3","six-index-shard-4","six-index-shard-5","six-index-shard-6","six-index-shard-7","six-index-final","w50-kept-six-classification"];
function attest(record,artifact,job,log){
  const fail=(s)=>{throw new Error(record.name+": "+s)};
  if(!Number.isSafeInteger(record.id)||!Number.isSafeInteger(record.run)||!Number.isSafeInteger(record.job))fail("invalid ID");
  if(!/^[a-f0-9]{40}$/.test(record.source)||!/^[a-f0-9]{64}$/.test(record.digest))fail("invalid pinned digest or commit");
  if(artifact.id!==record.id||artifact.name!==record.name||artifact.expired!==false||artifact.digest!=="sha256:"+record.digest)fail("artifact identity, availability, or digest mismatch");
  const w=artifact.workflow_run;
  if(!w||w.id!==record.run||w.head_sha!==record.source||!w.repository_id||w.repository_id!==w.head_repository_id)fail("workflow provenance mismatch");
  if(job.id!==record.job||job.run_id!==record.run||job.status!=="completed"||job.conclusion!=="success")fail("producer did not complete successfully");
  if(job.head_sha&&job.head_sha!==record.source)fail("producer head mismatch");
  const suffix="Artifact "+record.name+".zip successfully finalized. Artifact ID "+record.id;
  if(!log.split(/\r?\n/).some(line=>line.endsWith(suffix)))fail("producer log does not attest exact upload");
  return {...record,size_in_bytes:artifact.size_in_bytes,job_name:job.name};
}
function complete(records,required){
  const names=records.map(x=>["w50-original-six-interval-universal-kernel","w50-git-111-traditional-and-modular"].includes(x.name)?"w50-kept-six-classification":x.name);
  if(new Set(names).size!==names.length||new Set(records.map(x=>x.id)).size!==records.length)throw Error("duplicate artifact");
  if(names.some(n=>!required.includes(n)))throw Error("unexpected artifact name");
  const missing=required.filter(n=>!names.includes(n));
  return {complete:missing.length===0,missing,artifacts:records};
}
function api(path){return execFileSync("gh",["api",path],{encoding:"utf8",maxBuffer:128*1024*1024});}
const input=JSON.parse(readFileSync(process.argv[2],"utf8"));
const verified=input.artifacts.map(r=>{
  const a=JSON.parse(api(`repos/${REPO}/actions/artifacts/${r.id}`));
  const j=JSON.parse(api(`repos/${REPO}/actions/jobs/${r.job}`));
  const log=api(`repos/${REPO}/actions/jobs/${r.job}/logs`);
  return attest(r,a,j,log);
});
const result=complete(verified,REQUIRED);
if(!result.complete){console.error("Missing:",result.missing.join(", "));process.exit(2);}
console.log(JSON.stringify({artifacts:result.artifacts},null,2));
