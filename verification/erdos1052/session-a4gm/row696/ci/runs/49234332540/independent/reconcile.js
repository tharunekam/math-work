function utf8(s){const out=[];for(const c of s){const n=c.codePointAt(0);if(n<128)out.push(n);else if(n<2048)out.push(192|(n>>6),128|(n&63));else if(n<65536)out.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else out.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return out;}
function sha256Bytes(input){const bytes=Array.from(input),bits=bytes.length*8;bytes.push(128);while(bytes.length%64!==56)bytes.push(0);const hi=Math.floor(bits/4294967296),lo=bits>>>0;for(const n of[hi,lo])bytes.push((n>>>24)&255,(n>>>16)&255,(n>>>8)&255,n&255);
const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));
for(let o=0;o<bytes.length;o+=64){const W=new Array(64);for(let i=0;i<16;i++)W[i]=((bytes[o+4*i]<<24)|(bytes[o+4*i+1]<<16)|(bytes[o+4*i+2]<<8)|bytes[o+4*i+3])>>>0;for(let i=16;i<64;i++){const a=W[i-15],b=W[i-2];W[i]=(W[i-16]+(r(a,7)^r(a,18)^(a>>>3))+W[i-7]+(r(b,17)^r(b,19)^(b>>>10)))>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(r(e,6)^r(e,11)^r(e,25))+((e&f)^(~e&g))+K[i]+W[i])>>>0,t2=((r(a,2)^r(a,13)^r(a,22))+((a&b)^(a&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}const v=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;}return H.map(x=>x.toString(16).padStart(8,"0")).join("");}
function sha256(s){return sha256Bytes(utf8(s));}
function must(v,m){if(!v)throw new Error(m);}
const B64="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
function encode64(bytes){let out="";for(let i=0;i<bytes.length;i+=3){const a=bytes[i],b=i+1<bytes.length?bytes[i+1]:0,c=i+2<bytes.length?bytes[i+2]:0;out+=B64[a>>>2]+B64[((a&3)<<4)|(b>>>4)]+(i+1<bytes.length?B64[((b&15)<<2)|(c>>>6)]:"=")+(i+2<bytes.length?B64[c&63]:"=");}return out;}
function decode64(text){must(typeof text==="string"&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(text),"Malformed base64");const out=[];for(let i=0;i<text.length;i+=4){const a=B64.indexOf(text[i]),b=B64.indexOf(text[i+1]),c=text[i+2]==="="?0:B64.indexOf(text[i+2]),d=text[i+3]==="="?0:B64.indexOf(text[i+3]);out.push((a<<2)|(b>>>4));if(text[i+2]!=="=")out.push(((b&15)<<4)|(c>>>2));if(text[i+3]!=="=")out.push(((c&3)<<6)|d);}must(encode64(out)===text,"Noncanonical base64");return out;}
function decodeUtf8(bytes){const out=[];for(let i=0;i<bytes.length;){const a=bytes[i++];let n=0,count=0,min=0;if(a<128){out.push(String.fromCodePoint(a));continue;}if(a>=194&&a<=223){n=a&31;count=1;min=128;}else if(a>=224&&a<=239){n=a&15;count=2;min=2048;}else if(a>=240&&a<=244){n=a&7;count=3;min=65536;}else throw new Error("Invalid UTF8 lead");must(i+count<=bytes.length,"Truncated UTF8");for(let j=0;j<count;j++){const b=bytes[i++];must((b&192)===128,"Invalid UTF8 continuation");n=(n<<6)|(b&63);}must(n>=min&&n<=1114111&&!(n>=55296&&n<=57343),"Noncanonical UTF8");out.push(String.fromCodePoint(n));}return out.join("");}
function parseExports(log){
 const groups=new Map(),records=[];let previousPath=null;
 for(const[lineIndex,line]of log.split("\n").entries()){
  const m=line.match(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z ROW696_A4GM_EXPORT (.*)$/);
  if(!m)continue;
  const r=JSON.parse(m[1]);
  must(typeof r.path==="string"&&r.path!==""&&!r.path.startsWith("/")&&!r.path.split("/").includes("..")&&!r.path.includes("\\"),"Unsafe export path");
  must(Number.isSafeInteger(r.bytes)&&r.bytes>=0&&Number.isSafeInteger(r.part)&&Number.isSafeInteger(r.parts)&&r.parts>=1&&r.part>=1&&r.part<=r.parts,"Invalid export sizes");
  must(/^[0-9a-f]{64}$/.test(r.sha256),"Invalid export digest");
  must(r.parts===Math.max(1,Math.ceil(r.bytes/36000)),"Invalid number of chunks");
  if(!groups.has(r.path)){must(r.part===1,"Missing initial chunk");groups.set(r.path,{path:r.path,bytes:r.bytes,sha256:r.sha256,parts:r.parts,chunks:[],logLines:[]});}
  const g=groups.get(r.path);must((previousPath===r.path||g.chunks.length===0)&&r.part===g.chunks.length+1,"Reordered or duplicated chunks");
  must(r.bytes===g.bytes&&r.sha256===g.sha256&&r.parts===g.parts,"Inconsistent chunk metadata");
  const data=decode64(r.base64);must(data.length===(r.part<r.parts?36000:r.bytes-36000*(r.parts-1)),"Chunk length mismatch");
  g.chunks.push(data);g.logLines.push(lineIndex+1);records.push({path:r.path,part:r.part,parts:r.parts,bytes:data.length});previousPath=r.path;
 }
 must(groups.size>0,"No actual export records");
 const files=new Map();
 for(const[path,g]of groups){must(g.chunks.length===g.parts,"Missing final chunk for "+path);const bytes=g.chunks.flat();must(bytes.length===g.bytes&&sha256Bytes(bytes)===g.sha256,"Export byte/hash mismatch: "+path);files.set(path,{path,bytes:g.bytes,sha256:g.sha256,data:bytes,text:decodeUtf8(bytes),parts:g.parts,logLines:g.logLines});}
 must(files.has("export-manifest.json"),"Export manifest missing");
 const entries=JSON.parse(files.get("export-manifest.json").text);must(Array.isArray(entries),"Export manifest is not an array");
 const index=new Map();for(const e of entries){must(e&&typeof e.path==="string"&&!index.has(e.path)&&Number.isSafeInteger(e.bytes)&&e.bytes>=0&&/^[0-9a-f]{64}$/.test(e.sha256),"Malformed or duplicate export index entry");index.set(e.path,e);}
 for(const[path,f]of files){if(path==="export-manifest.json")continue;const e=index.get(path);must(e&&e.bytes===f.bytes&&e.sha256===f.sha256,"Export/index mismatch: "+path);}
 const selected=entries.filter(e=>["receipt.json","toolchain.json","failure.traceback","manifest.json"].includes(e.path.split("/").pop())||/\.(stdout|stderr)$/.test(e.path)).map(e=>e.path);
 const expected=["export-manifest.json",...selected].sort(),actual=[...files.keys()].sort();must(JSON.stringify(expected)===JSON.stringify(actual),"Incomplete or unexpected selected-file export inventory");
 return {files,index,records,logBytes:utf8(log).length,logSha256:sha256(log)};
}


const ROW696 = (() => {
  const ci = "verification/erdos1052/session-a4gm/row696/ci/";
  const prefix = "lemmas.E1052SessionA4gm.Row696.";
  const modules = [
    "PureNumericDefault", "lemmas.H3ResidualF2f3.Composition",
    "lemmas.H3SegmentedF2f3.Adapter", "PackedWorklist",
    "lemmas.E1052SessionA4gm.Expand", "lemmas.E1052SessionA4gm.PackedAdvance",
    "lemmas.E1052SessionA4gm.ScanBridge", prefix+"Composition",
    prefix+"Binding", prefix+"Checkpoints",
    ...Array.from({length:33},(_,i)=>prefix+"Seg"+String(i).padStart(3,"0")),
    prefix+"Accepted", prefix+"ExpectedTypes", prefix+"SegmentAxioms"
  ];
  const scannerNames=["scan_sound","sound","single"].map(n=>"E1052H3Ced9.PackedWorklist."+n);
  const contractNames = [
    "E1052SessionA4gm.Row696.position", "E1052SessionA4gm.Row696.accepted",
    "E1052SessionA4gm.Row696.closed",
    "E1052SessionA4gm.Row696.ExpectedTypes.literal_position",
    "E1052SessionA4gm.Row696.ExpectedTypes.literal_original_acceptance",
    "E1052SessionA4gm.Row696.ExpectedTypes.literal_semantic_closure"
  ];
  const segmentNames=Array.from({length:33},(_,i)=>"E1052SessionA4gm.Row696.checked"+String(i).padStart(3,"0"));
  return {
    ci,prefix,modules,scannerNames,contractNames,segmentNames,
    session:"sess-20261214-0603-a4gm",
    candidate:"09ccdd3ccdd4555a4adcddbf3d36eba887226d6a",
    original:"61fa3e91347285df3e135ed9ecc204f34b9a0f56",
    repository:"tharunekam/math-work",
    branch:"swarm/problem-Erdos1052.erdos_1052",
    workflow:".github/workflows/e1052-row696-a4gm.yml",
    version:"Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)",
    archive:"890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235",
    archiveUrl:"https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst",
    manifest:"51ecbdc53e9a6eeba0a52c3569ce25ca281e50f188ee268c7699211e86212e3c",
    workflowHash:"b1aef45cb7e2540f629fa971612f8d01aaf931eb89583aff4a6e6865348603cc",
    segmentAudit:"9c13df5c819acc97bb553b97bde4c3709b6b8e110662dcd45be4d4b6b6c0afb6",
    driver39:"a98c7ca94b246ece154737d5668c64566d03ba7a09909a712e64e3ba84590df3",
    driver42:"190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0",
    formalConjectures:"9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    mathlib:"0df444a360eaa60ab8c11dca51a86af692955474",
    limits:{command_timeout_seconds:300,driver_timeout_seconds:2400,lean_heap_mib:1800,
      parallel_segment_workers:2,rss_limit_mib:2200,rss_poll_seconds:0.05}
  };
})();
function deepSame(a,b) {
  if(a===b)return true;
  if(a===null||b===null||typeof a!==typeof b)return false;
  if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>deepSame(v,b[i]));
  if(typeof a==="object"){const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return deepSame(ka,kb)&&ka.every(k=>deepSame(a[k],b[k]));}
  return false;
}
function exactAxioms(text,names) {
  const reports=[], pattern=/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs;
  let pos=0,m;
  while((m=pattern.exec(text))){
    must(!text.slice(pos,m.index).trim(),"Unparsed axiom audit prefix");
    const axioms=m[2]===undefined?[]:m[2].split(",").map(s=>s.trim()).filter(Boolean);
    must(new Set(axioms).size===axioms.length,"Duplicate axiom");
    must(axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)),"Unapproved axiom");
    reports.push({theorem:m[1],axioms});pos=pattern.lastIndex;
  }
  must(!text.slice(pos).trim(),"Unparsed axiom audit suffix");
  must(deepSame(reports.map(r=>r.theorem),names),"Missing, reordered or unexpected named axiom report");
  return reports;
}
function reconcileRow696(input) {
  const {log,run,jobs,artifacts,controls,expectedControl,expectedDriverHash}=input;
  const cfg=ROW696, p=parseExports(log);
  const files=p.files,index=p.index;
  const getFile=path=>{must(files.has(path),"Missing exported bytes: "+path);return files.get(path);};
  const getIndexed=path=>{must(index.has(path),"Missing manifest entry: "+path);return index.get(path);};
  const fileMatch=(actual,expected,msg)=>must(actual.bytes===expected.bytes&&actual.sha256===expected.sha256,msg);
  const r=JSON.parse(getFile("receipt.json").text);
  const m=JSON.parse(getFile("controls/"+cfg.ci+"manifest.json").text);
  must([cfg.driver39,cfg.driver42].includes(expectedDriverHash),"Unreviewed driver hash");
  const requiredReports=expectedDriverHash===cfg.driver42?42:39;
  must(run.status==="completed","Run is not terminal");
  must(run.head_sha===expectedControl&&/^[a-f0-9]{40}$/.test(expectedControl),"Wrong control event commit");
  must(run.repository?.full_name===cfg.repository&&run.event==="push"&&run.head_branch===cfg.branch&&run.path===cfg.workflow,"Run identity mismatch");
  must(Array.isArray(jobs)&&jobs.length===1,"Unexpected job inventory");
  const job=jobs[0];
  must(job.name==="exact-row"&&job.run_id===run.id&&job.status==="completed","Wrong or incomplete job");
  must(job.conclusion===run.conclusion,"Run/job conclusion mismatch");
  must(r.schema_version===1&&r.session_id===cfg.session,"Receipt identity");
  must(r.candidate_commit===cfg.candidate&&r.original_commit===cfg.original,"Immutable source pins");
  must(r.scope==="Exact original packet row696 only","Scope changed");
  must(r.official_stock_checked===false&&r.registered_H3_proved===false&&r.root_theorem_proved===false,"Unsupported scope claim");
  must(r.workflow.GITHUB_SHA===expectedControl&&r.workflow.GITHUB_RUN_ID===String(run.id)&&r.workflow.GITHUB_RUN_ATTEMPT===String(run.run_attempt),"Receipt/run mismatch");
  must(r.workflow.GITHUB_REPOSITORY===cfg.repository&&r.workflow.GITHUB_JOB==="exact-row"&&
    r.workflow.GITHUB_WORKFLOW_REF===cfg.repository+"/"+cfg.workflow+"@refs/heads/"+cfg.branch,"Workflow reference mismatch");
  must(r.source_binding_passed===true,"Source binding not completed");
  must(r.expected_module_count===46&&r.expected_segment_count===33&&r.expected_compile_and_replay_gates===92&&r.expected_named_axiom_reports===requiredReports,"Expected coverage mismatch");
  must(deepSame(r.expected_module_order,cfg.modules)&&deepSame(Object.keys(r.modules).sort(),cfg.modules.slice().sort()),"Exact module inventory mismatch");
  must(deepSame(r.limits,cfg.limits),"Resource limits changed");
  must(r.canonical_pins.formal_conjectures===cfg.formalConjectures&&r.canonical_pins.mathlib===cfg.mathlib&&r.canonical_pins.mathlib_cache_used===false&&r.canonical_pins.proof_imports==="Pinned Lean Init closure only","Canonical pins mismatch");
  must(sha256(getFile("controls/"+cfg.ci+"manifest.json").text)===cfg.manifest,"Unreviewed source manifest");
  must(m.candidate_commit===cfg.candidate&&m.original_commit===cfg.original&&deepSame(m.modules.map(x=>x.module),cfg.modules),"Manifest pins or inventory");
  must(deepSame(m.limits,cfg.limits)&&m.lean_archive_sha256===cfg.archive,"Manifest runtime contract");
  const expectedControlPaths=[cfg.workflow,cfg.ci+"SegmentAxioms.lean",cfg.ci+"launch.json",cfg.ci+"manifest.json",cfg.ci+"verify.py"];
  must(deepSame(Object.keys(r.controls).sort(),expectedControlPaths.slice().sort()),"Control inventory");
  for(const path of expectedControlPaths){
    must(typeof controls[path]==="string","Missing independently fetched control bytes: "+path);
    const exact={bytes:utf8(controls[path]).length,sha256:sha256(controls[path])};
    fileMatch(r.controls[path],exact,"Control receipt mismatch: "+path);
    fileMatch(getIndexed("controls/"+path),exact,"Control artifact-index mismatch: "+path);
  }
  must(sha256(controls[cfg.workflow])===cfg.workflowHash&&sha256(controls[cfg.ci+"SegmentAxioms.lean"])===cfg.segmentAudit&&sha256(controls[cfg.ci+"manifest.json"])===cfg.manifest&&sha256(controls[cfg.ci+"verify.py"])===expectedDriverHash,"Unreviewed controls");
  const launch=JSON.parse(controls[cfg.ci+"launch.json"]);
  must(launch.enabled===true&&launch.candidate_commit===cfg.candidate&&launch.session_id===cfg.session,"Launch disabled or wrong candidate");
  const moduleMap=new Map(m.modules.map(x=>[x.module,x]));
  let compiledModules=0,replayedModules=0,metadataBoundObjects=0;
  for(const module of cfg.modules){
    const entry=r.modules[module],ref=moduleMap.get(module);
    for(const key of Object.keys(ref))must(deepSame(entry[key],ref[key]),"Module manifest field mismatch: "+module+"."+key);
    const staged="native/"+module.replaceAll(".","/")+".lean";
    must(entry.staged_source===staged,"Staged source path mismatch");
    fileMatch(getIndexed(staged),ref,"Staged source index mismatch: "+module);
    must(Array.isArray(entry.imports)&&entry.imports.every(imp=>imp==="Init"||imp.startsWith("Init.")||cfg.modules.indexOf(imp)>=0&&cfg.modules.indexOf(imp)<cfg.modules.indexOf(module)),"Unbound/cyclic non-core import: "+module);
    must(typeof entry.compile_passed==="boolean"&&typeof entry.target_replay_passed==="boolean","Missing module status flags");
    if(entry.compile_passed){
      compiledModules++;
      must(/^[a-f0-9]{64}$/.test(entry.object_sha256)&&Number.isSafeInteger(entry.object_bytes)&&entry.object_bytes>0,"Missing compiled object metadata");
      fileMatch(getIndexed(staged.replace(/\.lean$/,".olean")),{bytes:entry.object_bytes,sha256:entry.object_sha256},"Object index mismatch: "+module);
      metadataBoundObjects++;
    }
    if(entry.target_replay_passed){
      replayedModules++;
      must(entry.compile_passed&&entry.status==="accepted_scoped_module","Invalid replay module state");
    }else must(entry.status==="pending","Unfinished module has unexpected status");
  }
  for(const e of m.evidence_inputs)fileMatch(getIndexed("inputs/"+e.source),e,"Evidence input index mismatch: "+e.source);
  const t=r.toolchain;
  must(deepSame(JSON.parse(getFile("toolchain.json").text),t),"Toolchain export differs from receipt");
  must(t.verified_archive_sha256===cfg.archive&&t.release_url===cfg.archiveUrl&&t.lean_version===cfg.version,"Toolchain binding");
  must(t.executable_directory.startsWith("/")&&/\/lean-4\.33\.1-linux\/bin$/.test(t.executable_directory),"Wrong absolute executable directory");
  must(deepSame(Object.keys(t.binary_sha256).sort(),["lean","leanchecker"])&&Object.values(t.binary_sha256).every(s=>/^[a-f0-9]{64}$/.test(s)),"Binary metadata");
  const native=r.environment.LEAN_PATH;
  must(native.startsWith("/")&&native.endsWith("/result/native")&&r.environment.LEAN_NUM_THREADS==="1"&&r.environment.ELAN_TOOLCHAIN==="leanprover/lean4:v4.33.1","Lean environment mismatch");
  const bin=t.executable_directory;
  const commands=new Map(),rawReports=new Map();
  let successfulProofCommands=0,versionCount=0,compileCommands=0,replayCommands=0;
  const expectedProofLabels=new Set(["lean-version",...cfg.modules.flatMap(n=>["compile-"+n,"kernel-"+n])]);
  const supportLabels=new Set(["git-head-control","git-head-candidate","git-head-original","install-download","install-extract"]);
  for(const cmd of r.commands){
    must(!commands.has(cmd.label),"Duplicate command label");
    commands.set(cmd.label,cmd);
    must(expectedProofLabels.has(cmd.label)||supportLabels.has(cmd.label),"Unexpected command label: "+cmd.label);
    must(Array.isArray(cmd.argv)&&typeof cmd.cwd==="string","Missing command invocation");
    must(Number.isFinite(cmd.wall_seconds)&&cmd.wall_seconds>=0&&Number.isFinite(cmd.peak_sampled_rss_kib)&&cmd.peak_sampled_rss_kib>=0,"Missing command resource facts");
    for(const suffix of ["stdout","stderr"]){
      const path="logs/"+cmd.label+"."+suffix;
      must(cmd[suffix+"_file"]===path,"Unexpected stream path");
      const stream=getFile(path);
      fileMatch(stream,{bytes:cmd[suffix+"_bytes"],sha256:cmd[suffix+"_sha256"]},"Command stream metadata mismatch: "+cmd.label);
    }
    must(cmd.rss_file==="logs/"+cmd.label+".rss.jsonl","Unexpected RSS path");
    fileMatch(getIndexed(cmd.rss_file),{bytes:cmd.rss_bytes,sha256:cmd.rss_sha256},"RSS index mismatch");
    const out=getFile(cmd.stdout_file).text,err=getFile(cmd.stderr_file).text;
    const passed=cmd.status==="passed"&&cmd.exit_code===0;
    if(passed)must(["timed_out","memory_limit_hit","cancelled_after_other_failure","interrupted"].every(k=>cmd[k]===false),"Passed command has failure marker");
    const module=cmd.label.replace(/^(compile|kernel)-/,"");
    if(cmd.label.startsWith("compile-")){
      must(cfg.modules.includes(module)&&cmd.kind==="compile","Unknown compile gate");
      must(cmd.cwd===native&&deepSame(cmd.argv,[bin+"/lean","-j1","-DElab.async=false","-DwarningAsError=true","-M1800","-o",native+"/"+module.replaceAll(".","/")+".olean",module.replaceAll(".","/")+".lean"]),"Compile command changed: "+module);
      compileCommands++;
      if(passed){
        must(err==="","Successful compile stderr");
        const names=module==="PackedWorklist"?cfg.scannerNames:module===cfg.prefix+"ExpectedTypes"?cfg.contractNames:module===cfg.prefix+"SegmentAxioms"?cfg.segmentNames:null;
        if(names)rawReports.set(module,exactAxioms(out,names));
        else must(out==="","Unexpected compile output: "+module);
      }
      if(r.modules[module].compile_passed){
        must(passed,"Module compile claim lacks successful actual command");
        if(rawReports.has(module))must(deepSame(r.modules[module].axiom_reports,rawReports.get(module)),"Recorded axiom reports mismatch");
      }
    }else if(cmd.label.startsWith("kernel-")){
      must(cfg.modules.includes(module)&&cmd.kind==="target-only-kernel-replay","Unknown replay gate");
      must(cmd.cwd===native&&deepSame(cmd.argv,[bin+"/leanchecker","--verbose",module]),"Replay invocation changed");
      must(r.modules[module].compile_passed,"Replay before accepted compile");
      replayCommands++;
      if(passed)must(out==="replaying "+module+"\n"&&err==="","Replay raw output mismatch");
      if(r.modules[module].target_replay_passed)must(passed,"Replay claim lacks passed command");
    }else if(cmd.label==="lean-version"){
      versionCount++;
      must(cmd.kind==="version"&&cmd.cwd===native&&deepSame(cmd.argv,[bin+"/lean","--version"]),"Version invocation changed");
      if(passed)must(out===cfg.version+"\n"&&err==="","Wrong actual Lean version");
    }else if(cmd.label.startsWith("git-head-")){
      must(cmd.kind==="source-binding"&&deepSame(cmd.argv,["git","rev-parse","HEAD"]),"Source binding invocation changed");
      const which=cmd.label.slice(9),pin={control:expectedControl,candidate:cfg.candidate,original:cfg.original}[which];
      must(cmd.cwd.endsWith("/"+which)&&passed&&out===pin+"\n"&&err==="","Actual checkout HEAD mismatch");
    }else{
      must(cmd.kind==="toolchain","Unexpected install kind");
      if(cmd.label==="install-download"){
        must(deepSame(cmd.argv,["curl","--fail","--location","--silent","--show-error","--retry","2","--retry-max-time","240","--max-time","180","--output",cmd.cwd+"/lean.tar.zst",cfg.archiveUrl]),"Download invocation changed");
      }else must(deepSame(cmd.argv,["tar","--zstd","-xf",cmd.cwd+"/lean.tar.zst","-C",cmd.cwd]),"Archive extraction changed");
      must(passed&&out===""&&err==="","Toolchain command failed/noisy");
    }
    if(expectedProofLabels.has(cmd.label)&&passed)successfulProofCommands++;
  }
  for(const module of cfg.modules){
    const entry=r.modules[module];
    if(entry.compile_passed)must(commands.has("compile-"+module),"Missing compile command");
    if(entry.target_replay_passed)must(commands.has("kernel-"+module),"Missing replay command");
  }
  must([...supportLabels].every(label=>commands.has(label))&&versionCount===1,"Incomplete bootstrap");
  const auditReports=[...rawReports.values()].flat();
  const matchedArtifacts=artifacts.filter(a=>a.name==="e1052-row696-a4gm-"+run.id+"-"+run.run_attempt);
  must(matchedArtifacts.length===1,"Missing or duplicate scoped artifact");
  const artifact=matchedArtifacts[0];
  must(artifact.workflow_run?.id===run.id&&artifact.workflow_run.head_sha===expectedControl&&!artifact.expired,"Artifact identity mismatch");
  must(/^sha256:[a-f0-9]{64}$/.test(artifact.digest)&&artifact.size_in_bytes>0,"Missing artifact API digest");
  const claimed=r.accepted_original_row===true;
  if(claimed){
    must(r.status==="accepted_original_row_kernel_replayed_exact_segments"&&r.exit_code===0&&r.errors.length===0,"Acceptance receipt status mismatch");
    must(r.actual_module_count===46&&r.actual_segment_count===33&&r.actual_successful_proof_gate_count===93&&r.actual_named_axiom_reports===requiredReports,"Actual coverage claims mismatch");
    must(compiledModules===46&&replayedModules===46&&compileCommands===46&&replayCommands===46&&successfulProofCommands===93,"Incomplete successful proof coverage");
    must(r.commands.length===98&&deepSame([...commands.keys()].sort(),[...expectedProofLabels,...supportLabels].sort()),"Command inventory mismatch");
    must(auditReports.length===requiredReports,"Incomplete raw named axiom reports");
    must(r.target_replay_semantics==="Each module independently replayed without --fresh; every non-core import was separately rebuilt and replayed in this same run.","Replay scope claim mismatch");
  }else must(r.status==="failed"&&r.exit_code!==0&&Array.isArray(r.errors)&&r.errors.length>0,"Unexpected non-acceptance receipt");
  const proofStep=job.steps.find(s=>s.name==="Bind all sources, install authenticated Lean and require every proof gate");
  must(proofStep?.status==="completed"&&proofStep.conclusion===(claimed?"success":"failure"),"CI proof step differs from receipt");
  const exportStep=job.steps.find(s=>s.name==="Export actual receipts and full command streams even on failure");
  const artifactStep=job.steps.find(s=>s.name==="Preserve source snapshots, native objects, RSS samples and every outcome");
  must(exportStep?.conclusion==="success"&&artifactStep?.conclusion==="success","Evidence export/upload did not succeed");
  const accepted=claimed&&run.conclusion==="success"&&job.conclusion==="success";
  return {
    schema_version:1,session_id:cfg.session,independent_integrity_verified:true,
    run_id:run.id,run_attempt:run.run_attempt,job_id:job.id,run_conclusion:run.conclusion,
    control_commit:expectedControl,candidate_commit:cfg.candidate,original_commit:cfg.original,
    reviewed_driver_sha256:expectedDriverHash,receipt_sha256:getFile("receipt.json").sha256,
    raw_job_log_utf8_bytes:p.logBytes,raw_job_log_utf8_sha256:p.logSha256,
    exported_file_count:files.size,export_chunk_count:p.records.length,artifact_index_file_count:index.size,
    actual_raw_successful_proof_commands:successfulProofCommands,actual_compile_commands:compileCommands,
    actual_replay_commands:replayCommands,accepted_module_compiles:compiledModules,accepted_module_replays:replayedModules,
    parsed_named_standard_axiom_reports:auditReports.length,
    full_coverage_required:{modules:46,segments:33,compile_and_replay_commands:92,version_commands:1,proof_commands:93,named_axiom_reports:requiredReports},
    receipt_claims_row_acceptance:claimed,independently_reconciled_row_acceptance:accepted,
    failure_errors:r.errors,artifact:{id:artifact.id,name:artifact.name,api_reported_size_bytes:artifact.size_in_bytes,
      api_reported_digest:artifact.digest,zip_downloaded:false,zip_bytes_independently_hashed:false},
    native_objects:{receipt_index_hashes_consistent:metadataBoundObjects,native_object_bytes_independently_downloaded:false,native_replay_was_in_ci:true,independent_local_replay_performed:false},
    official_stock_checked:false,registered_H3_proved:false,root_theorem_proved:false,
    qualification:"Exported UTF-8 bytes were independently reassembled and hashed. Unexported source/native-object/RSS files are bound by the authenticated CI index and receipt, not independently downloaded or replayed here."
  };
}
