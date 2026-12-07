"use strict";

// The flat original ZIP reader is from W9061571, Git e60a79b1fd5c333db1be18958112788644cd5816.
function unpackOriginalZip(bytes, archive) {
  const require = (check, message) => { if (!check) throw new Error(message); };
  const u16 = (p) => bytes[p] | (bytes[p + 1] << 8);
  const u32 = (p) => (bytes[p] | (bytes[p+1] << 8) | (bytes[p+2] << 16) | (bytes[p+3] << 24)) >>> 0;
  let end = -1;
  for (let p = bytes.length - 22; p >= Math.max(0, bytes.length - 65557); --p) {
    if (u32(p) === 0x06054b50 && p + 22 + u16(p+20) === bytes.length) { end = p; break; }
  }
  require(end >= 0 && u16(end+4) === 0 && u16(end+6) === 0, "Unsupported ZIP end record");
  const count = u16(end+10), start = u32(end+16);
  require(count > 0 && count !== 65535 && u16(end+8) === count && start + u32(end+12) === end,
    "Invalid single-disk ZIP central directory");
  const files = Object.create(null), ranges = [];
  let cursor = start;
  for (let i=0; i<count; ++i) {
    require(cursor+46 <= end && u32(cursor) === 0x02014b50, "Invalid central header");
    const flags = u16(cursor+8), method = u16(cursor+10), crc = u32(cursor+16);
    const packed = u32(cursor+20), size = u32(cursor+24), offset = u32(cursor+42);
    const n = u16(cursor+28), extra = u16(cursor+30), comment = u16(cursor+32);
    require(u16(cursor+34) === 0 && packed !== 0xffffffff && size !== 0xffffffff &&
      (flags & ~(2|4|8|2048)) === 0 && [0,8].includes(method), "Unsupported ZIP member encoding");
    require(cursor+46+n+extra+comment <= end, "Central entry exceeds directory");
    const name = archive.utf8(bytes.slice(cursor+46,cursor+46+n));
    require(/^[A-Za-z0-9._-]+$/.test(name) && ![".",".."].includes(name) && !(name in files),
      "Duplicate or non-flat receipt member");
    require(offset+30 <= start && u32(offset) === 0x04034b50 && u16(offset+6) === flags &&
      u16(offset+8) === method && u16(offset+26) === n, "Invalid local receipt header");
    require(archive.utf8(bytes.slice(offset+30,offset+30+n)) === name, "Member names disagree");
    if ((flags & 8) === 0) require(u32(offset+14) === crc && u32(offset+18) === packed &&
      u32(offset+22) === size, "Local CRC or sizes disagree");
    const data = offset+30+n+u16(offset+28);
    require(data+packed <= start, "ZIP payload exceeds local region");
    const content = bytes.slice(data,data+packed);
    let plain;
    if (method === 0) {
      require(packed === size, "Stored ZIP size mismatch"); plain = content;
    } else {
      const gzip = new Uint8Array(18+packed);
      gzip.set([31,139,8,0,0,0,0,0,0,255],0); gzip.set(content,10);
      for (let j=0;j<4;j++) { gzip[10+packed+j] = (crc >>> (j*8)) & 255;
        gzip[14+packed+j] = (size >>> (j*8)) & 255; }
      plain = archive.gunzip(gzip);
    }
    require(plain.length === size && archive.crc32(plain) === crc, "Receipt member integrity mismatch");
    files[name] = plain;
    ranges.push({offset,end:data+packed,flags,crc,packed,size});
    cursor += 46+n+extra+comment;
  }
  require(cursor === end, "Unparsed central records");
  ranges.sort((x,y)=>x.offset-y.offset);
  require(ranges[0].offset === 0, "Unexpected ZIP prefix");
  for (let i=0;i<ranges.length;i++) {
    const r = ranges[i], next = i+1<ranges.length?ranges[i+1].offset:start, gap = next-r.end;
    if ((r.flags & 8) === 0) require(gap === 0, "Overlapping header or unexpected padding");
    else {
      require(gap === 12 || gap === 16, "Invalid streamed ZIP descriptor length");
      if (gap === 16) require(u32(r.end) === 0x08074b50, "Invalid descriptor signature");
      const p = r.end+(gap===16?4:0);
      require(u32(p) === r.crc && u32(p+4) === r.packed && u32(p+8) === r.size,
        "Stream descriptor disagrees with the central entry");
    }
  }
  return files;
}


function verifyMacParentZip(raw, pin, portable, unzip){
  const demand=(v,message)=>{if(!v)throw new Error(message)};
  const head="d964ee19f39cf4f0da8e3fe67bdb394bf3b96400",base="7e6b05fc53cddc6821ff9ee689262533ae72e518",fork="6a859606b064819efe9b5243739e120a7cd291bd";
  const original="6098833f653126b3398d5827a352e3c171291b22", source="f38f52e2d00fa28e8c22e147411c0f9253682de4";
  const sourceSha="30e73f503d747c696d60e013b7826cc84886ccba4b4a4b940f4d7fac66eabc9d",formal="9097e2f90e66d2f6244209cb1c07f7120d17ec53",mathlib="0df444a360eaa60ab8c11dca51a86af692955474",lean="819816b2e0a3bf405af45ae5c7af2491d8f5bee6";
  const roles={"worker":["356e76327e560b2d286dc61fbe8e9fafa670cce7","7529f8db9bb42684c429321310d3853fc1e5a4b4",146471507180],"clean-fork":["d37db4bfef7ac02e115ea910ae39ae81a4caa75f","8f9f02bd575d5ce00572ea04a060df3ff9104710",146471506737]};
  const verifyKeys=(actual,expected,message)=>demand(Object.keys(expected).every(k=>Object.hasOwn(actual,k)&&JSON.stringify(actual[k])===JSON.stringify(expected[k])),message);
  const role=roles[pin.custody]; demand(role&&Number.isSafeInteger(pin.artifact)&&pin.artifact>0&&pin.job===role[2]&&pin.run===47772349878&&pin.attempt===1,"unrecognized original Green run, role or artifact");
  demand(raw.length===pin.bytes&&portable.sha256(raw)===pin.sha256,"original artifact digest");
  const files=unzip(raw,portable),str=n=>portable.utf8(files[n]),json=n=>JSON.parse(str(n));
  const hashed=new Set();
  for(const line of str("SHA256SUMS").trimEnd().split("\n")){
    const match=/^([0-9a-f]{64})  \.\/([A-Za-z0-9._-]+)$/.exec(line);
    demand(match&&match[2]!=="SHA256SUMS"&&Object.hasOwn(files,match[2])&&!hashed.has(match[2])&&portable.sha256(files[match[2]])===match[1],"invalid original member SHA256");
    hashed.add(match[2]);
  }
  demand(hashed.size+1===Object.keys(files).length,"unbound original member");
  const target="Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4",file="reductions/"+target+".R1.lean",theorem="OMA.R_"+target.replaceAll(".","_")+"_R1.main",registered="OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1.H4",prerequisite="reductions/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.lean";
  const bound=json("input.json"),execution=json("execution.json"),selectFork=pin.custody==="clean-fork"?fork:null;
  verifyKeys(bound,{file,target:registered,theorem,role:"reduction",worker_commit:head,canonical_base:base,fork_head:selectFork,git_blob:source,bytes:9731,sha256:sourceSha,source_worker_commit:role[0],source_manifest_blob:role[1],source_custody:pin.custody,execution_platform:"macos-15-intel",formal_commit:formal,mathlib_commit:mathlib,lean_commit:lean},"source or toolchain");
  const dir=bound.canonical_directory,root=dir?.replace(/\/canonical$/,"");
  demand(typeof dir==="string"&&dir.startsWith("/")&&root!==dir&&bound.result_directory===root+"/result","wrong checkout directories");
  const command=["bash",dir+"/tools/check.sh",file,bound.result_directory+"/verdict.json"];
  verifyKeys(execution,{platform_system:"Darwin",machine:"x86_64",command,cwd:dir,exit_status:0,outer_timeout_seconds:6800,outer_timeout_reached:false,original_build_timeout_seconds:1200,original_lean_timeout_seconds:1800,maxrss_units:"bytes on Darwin",enforced_memory_limit_bytes:null,checker_worktree_blob_after:original,source_worktree_blob_after:source,formal_commit_after:formal,mathlib_commit_after:mathlib},"wrong native execution");
  demand(JSON.stringify(json("command.json"))===JSON.stringify(command)&&str("command.txt").trim()===command.join(" "),"wrong stock invocation");
  demand(execution.wall_seconds>0&&Number.isSafeInteger(execution.rusage_children_maxrss_raw)&&execution.rusage_children_maxrss_raw>0,"missing resource observation");
  demand(str("lint.exit").trim()==="0"&&str("checker.exit").trim()==="0"&&!str("lint.stderr").trim(),"checker or syntax failure");
  demand(str("lean-version.txt").includes("version 4.33.1,")&&str("lean-version.txt").includes("commit "+lean),"wrong Lean binary");
  const verdict=json("verdict.json"),lint=json("lint.json"),expected={file,target:registered,theorem,type:"reduction",ok:true,errors:[]};
  verifyKeys(lint,expected,"wrong stock lint");verifyKeys(verdict,{...expected,verdict:"accepted",prerequisite},"wrong original verdict");
  const log=verdict.log,markers=[...log.matchAll(/^OMA_AUDIT_[0-9a-f]{32}$/gm)];
  demand(log.length<6000&&markers.length===1&&!/:\d+:\d+: (?:warning|error):/.test(log),"truncated or nonclean actual report");
  const tail=log.slice(markers[0].index+markers[0][0].length).trim(),prefix="'"+theorem+"' ";
  demand(tail.startsWith(prefix),"wrong audited theorem");
  const report=tail.slice(prefix.length);let axioms=[];
  if(report!=="does not depend on any axioms"){
    const a=/^depends on axioms:\s*\[([^\]]*)\]$/.exec(report);demand(a,"unrecognized axiom output");
    axioms=a[1].split(",").map(n=>n.trim());
  }
  demand(axioms.every(n=>["propext","Classical.choice","Quot.sound"].includes(n))&&new Set(axioms).size===axioms.length,"unapproved axiom");
  return {run:pin.run,job:pin.job,custody:pin.custody,artifact:pin.artifact,sha256:pin.sha256,archive_bytes:raw.length,members:Object.keys(files).length,source_git:source,source_sha256:sourceSha,registered,theorem,axioms,checker_exit:0,prerequisite,actual_rss_bytes:execution.rusage_children_maxrss_raw,enforced_memory_limit_bytes:null,command,verdict_sha256:portable.sha256(files["verdict.json"])};
}

function originalArchiveFromLog(log,pin,portable) {
  const demand=(v,s)=>{if(!v)throw new Error(s)};
  const find=(tag)=>log.split(/\r?\n/).map(s=>s.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z\s+/,"")).filter(s=>s.startsWith(tag+" ")).map(s=>s.slice(tag.length+1));
  const rows=find("W9061560_ARTIFACT"),parts=find("W9061560_ZIP");
  demand(rows.length===1,"missing unique ZIP metadata");
  const m=JSON.parse(rows[0]);
  demand(m.id===pin.artifact&&m.run===pin.run&&m.job===pin.job&&m.bytes===pin.bytes&&m.sha256===pin.sha256&&m.custody===pin.custody,"wrong original archive metadata");
  demand(m.chunks===Math.ceil(m.bytes/3072)&&parts.length===m.chunks,"missing original archive sections");
  const bytes=new Uint8Array(m.bytes),seen=new Set();
  for(const item of parts){
    const q=/^(\d+)\/(\d+) ([0-9A-Za-z+/=]+)$/.exec(item);demand(q,"malformed ZIP section");
    const i=Number(q[1]);demand(Number(q[2])===m.chunks&&i>=0&&i<m.chunks&&!seen.has(i),"duplicate or out-of-range ZIP section");
    const chunk=portable.base64(q[3]);demand(chunk.length===Math.min(3072,m.bytes-3072*i),"partial original ZIP section");
    bytes.set(chunk,3072*i);seen.add(i);
  }
  demand(portable.sha256(bytes)===pin.sha256,"wrong reconstructed ZIP digest");return bytes;
}
if(typeof module!=="undefined"){
  module.exports={verifyMacParentZip,originalArchiveFromLog,unpackOriginalZip};
  if(require.main===module){
    const fs=require("node:fs"), path=require("node:path"), crypto=require("node:crypto"), zlib=require("node:zlib");
    const [transcript,coordinates,destination]=process.argv.slice(2);
    if(!destination)throw Error("Usage: node recover_parent.cjs recovery-job.log original-artifact.json OUTPUT");
    const api={base64:s=>Buffer.from(s,"base64"),utf8:b=>new TextDecoder("utf-8",{fatal:true}).decode(b),
      sha256:b=>crypto.createHash("sha256").update(b).digest("hex"),gunzip:b=>zlib.gunzipSync(b),crc32:b=>{
        let value=0xffffffff;for(const byte of b){value^=byte;for(let i=0;i<8;i++)value=(value>>>1)^((value&1)?0xedb88320:0);}
        return (value^0xffffffff)>>>0;
      }};
    const pin=JSON.parse(fs.readFileSync(coordinates,"utf8"));
    const raw=originalArchiveFromLog(fs.readFileSync(transcript,"utf8"),pin,api);
    const verified=verifyMacParentZip(raw,pin,api,unpackOriginalZip),files=unpackOriginalZip(raw,api);
    fs.mkdirSync(destination,{recursive:true});
    fs.writeFileSync(path.join(destination,"original-artifact.zip"),raw);
    for(const [name,data] of Object.entries(files))fs.writeFileSync(path.join(destination,name),data);
    fs.writeFileSync(path.join(destination,"independent-archive.json"),JSON.stringify(verified,null,2)+"\n");
    console.log(JSON.stringify(verified));
  }
}
