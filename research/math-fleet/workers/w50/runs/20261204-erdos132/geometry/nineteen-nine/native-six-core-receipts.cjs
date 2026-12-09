'use strict';
const constants=[
0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function sha256(text){
 const bytes=[];
 for(const character of text){
  let c=character.codePointAt(0);if(c>=0xd800&&c<=0xdfff)c=0xfffd;
  if(c<128)bytes.push(c);
  else if(c<2048)bytes.push(192|(c>>6),128|(c&63));
  else if(c<65536)bytes.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
  else bytes.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
 }
 const bitLength=bytes.length*8,high=Math.floor(bitLength/4294967296),low=bitLength>>>0;
 bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
 for(const word of [high,low])for(let shift=24;shift>=0;shift-=8)bytes.push((word>>>shift)&255);
 const state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],words=new Uint32Array(64);
 const rotate=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let offset=0;offset<bytes.length;offset+=64){
  for(let i=0;i<16;i++)words[i]=((bytes[offset+4*i]<<24)|(bytes[offset+4*i+1]<<16)|(bytes[offset+4*i+2]<<8)|bytes[offset+4*i+3])>>>0;
  for(let i=16;i<64;i++){const x=words[i-15],y=words[i-2],a=rotate(x,7)^rotate(x,18)^(x>>>3),b=rotate(y,17)^rotate(y,19)^(y>>>10);words[i]=(words[i-16]+a+words[i-7]+b)>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++){
   const first=(h+(rotate(e,6)^rotate(e,11)^rotate(e,25))+((e&f)^((~e)&g))+constants[i]+words[i])>>>0;
   const second=((rotate(a,2)^rotate(a,13)^rotate(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   [a,b,c,d,e,f,g,h]=[(first+second)>>>0,a,b,c,(d+first)>>>0,e,f,g];
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,'0')).join('');
}

function decodeLog(log){
 const groups=new Map();
 function group(id,kind){const key=id+'/'+kind;if(!groups.has(key))groups.set(key,{id,kind,chunks:new Map()});return groups.get(key);}
 for(const line of log.split(/\r?\n/)){
  const header=line.indexOf('W50_SIX_HEADER '),receipt=line.indexOf('W50_SIX_RECEIPT ');
  if(header>=0){
   const value=JSON.parse(line.slice(header+15)),g=group(value.id,value.kind);
   if(g.header&&JSON.stringify(g.header)!==JSON.stringify(value))throw Error('conflicting native receipt header');
   g.header=value;
  }else if(receipt>=0){
   const value=JSON.parse(line.slice(receipt+16)),g=group(value.id,value.kind);
   if(!Number.isInteger(value.index)||value.index<0||!Number.isInteger(value.count)||value.index>=value.count||typeof value.chunk!=='string')throw Error('invalid native receipt chunk');
   if(g.count!==undefined&&g.count!==value.count)throw Error('conflicting native chunk count');
   if(g.chunks.has(value.index)&&g.chunks.get(value.index)!==value.chunk)throw Error('conflicting native receipt chunk');
   g.count=value.count;g.chunks.set(value.index,value.chunk);
  }
 }
 const records=[],incomplete=[];
 for(const g of groups.values()){
  if(!g.header||g.header.chunks!==g.count||g.chunks.size!==g.count){incomplete.push({id:g.id,kind:g.kind,header:g.header||null,received:g.chunks.size});continue;}
  const text=Array.from({length:g.count},(_,i)=>g.chunks.get(i)).join(''),digest=sha256(text);
  if(digest!==g.header.sha256)throw Error('native receipt digest mismatch');
  records.push({id:g.id,kind:g.kind,sha256:digest,value:JSON.parse(text)});
 }
 return {records,incomplete};
}

function verifyCase(decoded,expected){
 if(decoded.incomplete.length)throw Error('incomplete native case log');
 if(decoded.records.length!==8||decoded.records.some(r=>r.id!==expected.id))throw Error('native case record count mismatch');
 const complete=decoded.records.find(r=>r.kind==='complete');
 const parts=Array.from({length:7},(_,i)=>decoded.records.find(r=>r.kind==='part-'+i));
 if(!complete||parts.some(p=>!p))throw Error('missing native root-spoke range');
 const result=complete.value,records=parts.map(p=>p.value.record);
 const {combineParts}=require('./six-core-nine-checkpointed.cjs');
 if(JSON.stringify(combineParts(records))!==JSON.stringify(result.record))throw Error('native combined record mismatch');
 if(result.word!==expected.word||result.id!==expected.id||result.first!==0||result.last!==7||result.sourceCommit!==expected.sourceCommit||result.indexCommit!==expected.indexCommit||result.hereditarySix!==expected.hereditarySix)throw Error('native input provenance mismatch');
 if(records.some(r=>r.sourceCommit!==expected.sourceCommit))throw Error('native part source mismatch');
 if(result.joint.profiles!==result.record.generic.length)throw Error('native generic-profile count mismatch');
 const grades=result.record.finite.concat(result.joint.finite).flatMap(s=>s.grades);
 const words=[...new Set(grades.flatMap(g=>g.words||[]).concat(result.joint.words))],open=grades.filter(g=>g.open||(!g.empty&&!Array.isArray(g.words)));
 if(JSON.stringify(words)!==JSON.stringify(result.words)||JSON.stringify(open)!==JSON.stringify(result.open))throw Error('native grade union mismatch');
 const native=result.native;
 if(!native||native.exitStatus!==0||native.sourceCommit!==expected.sourceCommit||native.indexCommit!==expected.indexCommit||native.catalogueCommit!==expected.catalogueCommit||native.gitHead!==expected.workflowCommit||native.runnerSha256!==expected.runnerSha256||native.command.at(-1)!==String(expected.id)||!/^v\d+\.\d+\.\d+/.test(native.runtime))throw Error('native runtime receipt mismatch');
 if(expected.jobConclusion!=='success')throw Error('native workflow job did not pass');
 return result;
}

module.exports={sha256,decodeLog,verifyCase};
