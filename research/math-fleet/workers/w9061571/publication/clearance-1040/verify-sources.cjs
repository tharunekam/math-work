"use strict";
const assert = require("node:assert/strict");
const {execFileSync} = require("node:child_process");
const {createHash} = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");

function gitJson(oid) {
  assert.match(oid,/^[0-9a-f]{40}$/);
  const bytes=execFileSync("git",["cat-file","blob",oid],{maxBuffer:64*1024*1024});
  const calculated=createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
  assert.equal(calculated,oid);
  return JSON.parse(bytes);
}
function main(manifest,read) {
  const expected=read(manifest.roster_git), records=[...read(manifest.priority_sources_git)];
  for(const [offset,count,failures,oid] of manifest.post_priority_source_shards){
    const shard=read(oid);
    assert.equal(shard.offset,offset);assert.equal(shard.complete.length,count);assert.equal(shard.failures.length,failures);
    records.push(...shard.complete);
  }
  records.push(...read(manifest.hole_1_to_4_git),read(manifest.hole_5_git));
  const key=(n,h,b)=>n+"/"+h+"/"+b;
  const wanted=new Set(expected.map(r=>key(r.number,r.headSha,r.baseSha))), seen=new Set;
  assert.equal(wanted.size,expected.length);
  const totals={}, hits={A262:[],A67599:[],GreenAll:[],GreenGuard:[]};
  const target="Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4";
  let files=0;
  for(const r of records){
    const id=key(r.number,r.expected_head,r.roster_base);
    assert(wanted.has(id)&&!seen.has(id)&&r.source_files_read);seen.add(id);
    const meth=r.source_read_method,c=r.comparison;
    if(meth==="IMMUTABLE_BASE_HEAD_COMPARE"){
      assert.equal(c.base,r.roster_base);assert.equal(c.final_commit,r.expected_head);
      assert.equal(c.returned_commits.at(-1),r.expected_head);assert.equal(c.ahead_by,c.total_commits);
      assert(c.ahead_by>0&&["ahead","diverged"].includes(c.status)&&r.files.length<300);
    }else if(meth==="IMMUTABLE_COMPACT_COMPARE_EXACT_SOLE_PARENT"){
      assert.equal(c.head,r.expected_head);assert.equal(c.base,r.roster_base);assert.equal(c.total_commits,1);
      assert.equal(c.base_commit.sha,r.roster_base);assert.equal(c.merge_base_commit.sha,r.roster_base);
      assert.equal(r.actual_verified_commit.sha,r.expected_head);assert.deepEqual(r.actual_verified_commit.parents,[r.roster_base]);
      assert.deepEqual(c.files,r.files);assert(!c.too_large&&r.files.length<300);
    }else{
      assert.equal(meth,"BRACKETED_ORIGINAL_PR_FILES");
      for(const snapshot of [r.before,r.after]){
        assert.equal(snapshot.head,r.expected_head);assert.equal(snapshot.base,r.roster_base);assert.equal(snapshot.changed_files,r.files.length);
      }
    }
    totals[meth]=(totals[meth]||0)+1;
    assert.equal(r.files.length,new Set(r.files.map(f=>f.filename)).size);
    for(const f of r.files){
      files++;if(meth!=="IMMUTABLE_COMPACT_COMPARE_EXACT_SOLE_PARENT")assert.match(f.sha,/^[a-f0-9]{40}$/);
      for(const n of [f.filename,f.previous_filename].filter(Boolean)){
        if(/a262982/i.test(n))hits.A262.push([r.number,n]);
        if(/a67599/i.test(n))hits.A67599.push([r.number,n]);
        if(!/green14\.w_3_15/i.test(n))continue;
        hits.GreenAll.push([r.number,n]);
        const stem=n.split("/")[1].replace(/\.lean$/,"");
        if(stem===target||stem.startsWith(target+".")||(/^(proofs|disproofs)\//.test(n)&&target.startsWith(stem+".")))hits.GreenGuard.push([r.number,n]);
      }
    }
  }
  assert.equal(seen.size,wanted.size);assert.equal(seen.size,manifest.source_versions);
  assert.equal(files,manifest.changed_entries);assert.deepEqual(totals,manifest.verification_methods);
  assert.deepEqual(hits,manifest.matching_all_families_and_strict_Green_guard);
  return {verified_source_tuples:seen.size,changed_entries:files,methods:totals};
}
if(require.main===module){
  const m=JSON.parse(fs.readFileSync(process.argv[2]||path.join(__dirname,"complete-source-manifest.json")));
  process.stdout.write(JSON.stringify(main(m,gitJson),null,2)+"\n");
}
module.exports=main;
