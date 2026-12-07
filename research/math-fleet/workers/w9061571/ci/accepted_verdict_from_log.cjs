"use strict";
const assert = require("node:assert/strict");

function originalVerdict(rawLog, job, binding) {
  assert.equal(job.id,binding.job);
  assert.equal(job.run_id,binding.run);
  assert.equal(job.head_sha,binding.worker);
  assert.equal(job.html_url,
    "https://github.com/tharunekam/math-work/actions/runs/"+binding.run+"/job/"+binding.job);
  assert.equal(job.status,"completed");
  assert.equal(job.conclusion,"success");
  for (const name of [binding.checker_step,"Require a complete warning-free Lean diagnostic log"]) {
    const steps = job.steps.filter(s => s.name === name);
    assert.equal(steps.length,1);
    assert.equal(steps[0].status,"completed");
    assert.equal(steps[0].conclusion,"success");
  }

  const copies = new Set();
  for (const raw of rawLog.split(/\r?\n/)) {
    const line = raw.replace(/^\uFEFF?\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d+Z /,"");
    if (!line.startsWith("{")) continue;
    let v;
    try { v = JSON.parse(line); } catch { continue; }
    if (v.file === binding.file && typeof v.verdict === "string") copies.add(line);
  }
  assert.equal(copies.size,1,"Expected exactly one distinct printed stock verdict");
  const text = [...copies][0];
  const v = JSON.parse(text);
  for (const key of ["file","target","type","theorem","prerequisite"])
    assert.equal(v[key],binding[key]);
  assert.equal(v.verdict,"accepted");
  assert.equal(v.ok,true);
  assert.deepEqual(v.errors,[]);
  assert.equal(typeof v.log,"string");
  assert([...v.log].length<6000,"Original compiler log reached its truncation cap");
  assert(!/:\d+:\d+: (?:warning|error):/.test(v.log),"Diagnostic in compiler output");
  const lines = v.log.split(/\r?\n/);
  const markers = lines.map((s,i)=>/^OMA_AUDIT_[0-9a-f]{32}$/.test(s)?i:-1).filter(i=>i>=0);
  assert.equal(markers.length,1,"Expected one nonce-bound axiom audit");
  const tail = lines.slice(markers[0]+1).join("\n").trim();
  const prefix = "'"+binding.theorem+"' depends on axioms: [";
  let axioms = [];
  if (tail !== "'"+binding.theorem+"' does not depend on any axioms") {
    assert(tail.startsWith(prefix) && tail.endsWith("]"),"Malformed axiom report");
    axioms = tail.slice(prefix.length,-1).split(", ");
    for (const a of axioms) assert(["propext","Classical.choice","Quot.sound"].includes(a));
  }
  // Original tools/check.sh prints one UTF-8 JSON line with its final newline.
  return { text:text+"\n", axioms };
}
if (require.main === module) {
  const fs = require("node:fs"), { createHash } = require("node:crypto");
  const [logs,metadata,expected,out] = process.argv.slice(2);
  function read(path) { return JSON.parse(fs.readFileSync(path,"utf8")); }
  const result=originalVerdict(fs.readFileSync(logs,"utf8"),read(metadata),read(expected));
  const bytes=Buffer.from(result.text,"utf8");
  if (fs.existsSync(out)) assert(bytes.equals(fs.readFileSync(out)),"Existing verdict differs");
  else fs.writeFileSync(out,bytes,{flag:"wx"});
  console.log(JSON.stringify({sha256:createHash("sha256").update(bytes).digest("hex"),
    git:createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex"),
    bytes:bytes.length,axioms:result.axioms}));
}
module.exports = originalVerdict;
