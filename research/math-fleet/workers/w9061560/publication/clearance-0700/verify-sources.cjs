"use strict";

function verifySources(roster, records) {
  const require=(ok,why)=>{if(!ok)throw new Error(why);};
  const hash=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
  const byNumber=new Map(roster.rows.map(r=>[r.number,r]));
  require(byNumber.size===roster.count&&records.length===roster.count,"incomplete roster");
  const checked=new Set(),methods={},statuses={},family={green:[],a262982:[],a67599:[]};
  let count=0;
  for(const r of records) {
    const b=byNumber.get(r.number), tag=String(r.number);
    require(b&&!checked.has(r.number),"duplicate/unlisted PR "+tag);
    checked.add(r.number);
    require(r.expected_head===b.headSha&&r.roster_base===b.baseSha&&hash(b.headSha)&&hash(b.baseSha)&&r.source_files_read===true,"unbound source "+tag);
    require(Array.isArray(r.files)&&new Set(r.files.map(f=>f.filename)).size===r.files.length,"invalid filenames "+tag);
    if(r.status==="IMMUTABLE_COMPARISON_COMPLETE") {
      const c=r.comparison;
      require(r.url==="https://api.github.com/repos/lefttosolve2/open-math-agents/compare/"+b.baseSha+"..."+b.headSha,"wrong immutable URL "+tag);
      require(c&&c.base===b.baseSha&&c.final_commit===b.headSha&&c.returned_commits.at(-1)===b.headSha&&c.returned_commits.every(hash)&&hash(c.merge_base),"wrong immutable endpoints "+tag);
      require(["ahead","diverged"].includes(c.status)&&c.total_commits===c.ahead_by&&Number.isSafeInteger(c.total_commits)&&c.total_commits>0&&r.files.length<300,"possibly truncated comparison "+tag);
    } else {
      require(r.status==="PINNED_CHANGED_FILES_COMPLETE","unrecognized method "+tag);
      for(const h of [r.before,r.after])require(h&&h.head===b.headSha&&h.base===b.baseSha&&h.changed_files===r.files.length&&r.files.length<=3000,"unstable original PR "+tag);
    }
    methods[r.status]=(methods[r.status]||0)+1;
    for(const f of r.files) {
      require(typeof f.filename==="string"&&f.filename.length>0&&hash(f.sha)&&["added","modified","removed","renamed","copied","changed","unchanged"].includes(f.status),"unbound filename or blob "+tag);
      if(f.status==="renamed")require(typeof f.previous_filename==="string"&&f.previous_filename.length>0,"missing rename origin "+tag);
      count++;statuses[f.status]=(statuses[f.status]||0)+1;
      for(const name of [f.filename,f.previous_filename].filter(Boolean)){
        const flat=name.toLowerCase().replace(/[-_]/g,"");
        for(const [key,match] of [["green",/green14\.w315/],["a262982",/a0?262982/],["a67599",/a0?67599/]])if(match.test(flat))family[key].push({number:r.number,head:b.headSha,filename:name});
      }
    }
  }
  return {range:roster.range,versions:checked.size,changed_file_entries:count,methods,file_statuses:statuses,family_matches:family};
}
if(typeof module!=="undefined"){
  module.exports=verifySources;
  if(require.main===module){
    const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
    const dir=process.argv[2]||__dirname;
    const read=n=>fs.readFileSync(path.join(dir,n));
    const manifest=JSON.parse(read("manifest.json"));
    for(const input of manifest.inputs){
      const bytes=read(input.path);
      if(bytes.length!==input.bytes||crypto.createHash("sha256").update(bytes).digest("hex")!==input.sha256)throw new Error("unbound bytes "+input.path);
    }
    const json=n=>JSON.parse(read(n));
    const roster=json("roster.json");
    const meta=require(path.join(path.resolve(dir),"verify-metadata.cjs"))(json("pulls.json"),json("search.json"),json("controls.json"),roster);
    if(JSON.stringify(meta)!==JSON.stringify(json("metadata-replay.json")))throw new Error("metadata replay mismatch");
    const outcome=verifySources(roster,manifest.source_shards.flatMap(json));
    if(JSON.stringify(outcome)!==JSON.stringify(manifest.source_result))throw new Error("source replay mismatch");
    console.log(JSON.stringify(outcome,null,2));
  }
}
