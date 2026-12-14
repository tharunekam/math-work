(function (log, helper) {
"use strict";
const marker="OMA_ARTIFACT_V1 ", rows=log.split(/\r?\n/);
const records=[];
for(const line of rows) {
  const pos=line.indexOf(marker);
  if(pos<0) continue;
  if(pos>0 && !/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z\s+$/.test(line.slice(0,pos)))
    throw Error("Unexpected record prefix");
  records.push(JSON.parse(line.slice(pos+marker.length)));
}
const payloads=new Map(), begins=[], completes=[];
let finished=false;
for(const r of records) {
  if(finished) throw Error("Record after completion");
  if(r.record==="begin") { if(begins.length||payloads.size)throw Error("Repeated/late begin"); begins.push(r);continue; }
  if(r.record==="complete") { completes.push(r);finished=true;continue; }
  if(r.record==="error") throw Error("Exporter reported error");
  if(r.record!=="payload" && r.record!=="chunk") throw Error("Unknown record");
  if(!["archive","member","file","manifest"].includes(r.kind)||typeof r.path!=="string"||
     !r.path||r.path.startsWith("/")||r.path.includes("\\")||r.path.includes("\0")||
     r.path.split("/").some(p=>p===""||p==="."||p==="..")) throw Error("Unsafe payload name");
  const key=r.kind+"\0"+r.path;
  if(r.record==="payload") {
    if(payloads.has(key))throw Error("Duplicate payload");
    if(!Number.isSafeInteger(r.bytes)||r.bytes<0||r.bytes>128*1024*1024||
       !Number.isSafeInteger(r.chunks)||r.chunks!==Math.ceil(r.bytes/16384)||
       !/^[0-9a-f]{64}$/.test(r.sha256)||!/^[0-9a-f]{40}$/.test(r.git_blob))
       throw Error("Invalid payload metadata");
    payloads.set(key,{meta:r,chunks:new Map()});
  } else {
    const p=payloads.get(key);
    if(!p||!Number.isSafeInteger(r.index)||r.index<0||r.index>=p.meta.chunks||
       r.total!==p.meta.chunks||p.chunks.has(r.index)||typeof r.data!=="string")
       throw Error("Invalid chunk metadata");
    const data=helper.decodeBase64Strict(r.data);
    if(data.length!==(r.index===p.meta.chunks-1?p.meta.bytes-r.index*16384:16384))
      throw Error("Invalid chunk size");
    p.chunks.set(r.index,data);
  }
}
if(completes.length!==1)throw Error("Missing exact completion");
function toBase64(data) {
  const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const parts=[];
  for(let i=0;i<data.length;i+=3) {
    const a=data[i],hasB=i+1<data.length,hasC=i+2<data.length,b=hasB?data[i+1]:0,c=hasC?data[i+2]:0;
    parts.push(chars[a>>>2]+chars[((a&3)<<4)|(b>>>4)]+(hasB?chars[((b&15)<<2)|(c>>>6)]:"=")+(hasC?chars[c&63]:"="));
  }
  return parts.join("");
}
const out=[];
for(const {meta,chunks} of payloads.values()) {
  if(chunks.size!==meta.chunks)throw Error("Missing chunk");
  const data=new Uint8Array(meta.bytes);
  for(let i=0;i<meta.chunks;i++) { if(!chunks.has(i))throw Error("Chunk gap");data.set(chunks.get(i),i*16384); }
  if(helper.sha256(data)!==meta.sha256||helper.gitBlobSHA1(data)!==meta.git_blob)
    throw Error("Payload hash mismatch: "+meta.path);
  const record={...meta};
  delete record.record;
  if(meta.kind==="archive") record.base64=toBase64(data);
  else record.content=helper.decodeUTF8(data);
  out.push(record);
}
const manifestPayload=out.filter(p=>p.kind==="manifest"&&p.path==="__export_manifest__.json");
if(manifestPayload.length!==1)throw Error("Missing manifest payload");
const m=manifestPayload[0], c=completes[0];
for(const field of ["kind","path","bytes","sha256","git_blob","chunks"]) {
  if(c.manifest?.[field]!==m[field])throw Error("Completion does not bind manifest");
}
if(c.payload_count!==undefined&&c.payload_count!==out.length-1)throw Error("Wrong payload count");
return {begin:begins[0]||null,complete:c,record_count:records.length,payloads:out,manifest:JSON.parse(m.content)};
})