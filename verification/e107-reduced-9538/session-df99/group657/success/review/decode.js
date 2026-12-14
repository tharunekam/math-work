function makeHashes() {
 function bytes(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return Uint8Array.from(a);}
 function concat(...parts){const a=new Uint8Array(parts.reduce((s,p)=>s+p.length,0));let n=0;for(const p of parts){a.set(p,n);n+=p.length;}return a;}
 function padded(input){const b=typeof input==='string'?bytes(input):input;const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const bits=b.length*8;for(let i=0;i<8;i++)a[n-1-i]=Math.floor(bits/2**(8*i))&255;return a;}
 const hex=x=>(x>>>0).toString(16).padStart(8,'0');
 function sha1(input){const a=padded(input),w=new Uint32Array(80);let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;const rot=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){for(let i=0;i<16;i++)w[i]=(a[off+i*4]<<24)|(a[off+i*4+1]<<16)|(a[off+i*4+2]<<8)|a[off+i*4+3];for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let A=h0,B=h1,C=h2,D=h3,E=h4;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rot(A,5)+f+E+k+w[i])>>>0;E=D;D=C;C=rot(B,30);B=A;A=t;}h0=(h0+A)>>>0;h1=(h1+B)>>>0;h2=(h2+C)>>>0;h3=(h3+D)>>>0;h4=(h4+E)>>>0;}return[h0,h1,h2,h3,h4].map(hex).join('');}
 function sha256(input){const a=padded(input),w=new Uint32Array(64);const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const rot=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){for(let i=0;i<16;i++)w[i]=(a[off+i*4]<<24)|(a[off+i*4+1]<<16)|(a[off+i*4+2]<<8)|a[off+i*4+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rot(x,7)^rot(x,18)^(x>>>3))+w[i-7]+(rot(y,17)^rot(y,19)^(y>>>10)))>>>0;}let[A,B,C,D,E,F,G,J]=H;for(let i=0;i<64;i++){const t1=(J+(rot(E,6)^rot(E,11)^rot(E,25))+((E&F)^(~E&G))+K[i]+w[i])>>>0,t2=((rot(A,2)^rot(A,13)^rot(A,22))+((A&B)^(A&C)^(B&C)))>>>0;J=G;G=F;F=E;E=(D+t1)>>>0;D=C;C=B;B=A;A=(t1+t2)>>>0;}H=H.map((h,i)=>(h+[A,B,C,D,E,F,G,J][i])>>>0);}return H.map(hex).join('');}
 function fp(s){const b=typeof s==='string'?bytes(s):s;return{bytes:b.length,sha256:sha256(b),git_blob:sha1(concat(bytes('blob '+b.length+'\0'),b))};}
 function fromHex(s){if(!/^[0-9a-f]*$/.test(s)||s.length%2)throw Error('bad hex');return Uint8Array.from(s.match(/../g)||[],h=>parseInt(h,16));}
 return{bytes,concat,sha1,sha256,fp,fromHex};
}

function makeCodec() {
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 function base64(bytes){let out="";for(let i=0;i<bytes.length;i+=3){const x=(bytes[i]<<16)|((bytes[i+1]??0)<<8)|(bytes[i+2]??0);out+=alphabet[(x>>>18)&63]+alphabet[(x>>>12)&63]+(i+1<bytes.length?alphabet[(x>>>6)&63]:"=")+(i+2<bytes.length?alphabet[x&63]:"=");}return out;}
 function unbase64(s){if(typeof s!=="string"||s.length%4||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("invalid base64");const n=s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0),out=new Uint8Array(n);let p=0;for(let i=0;i<s.length;i+=4){const x=(alphabet.indexOf(s[i])<<18)|(alphabet.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:alphabet.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:alphabet.indexOf(s[i+3]));if(p<n)out[p++]=(x>>>16)&255;if(p<n)out[p++]=(x>>>8)&255;if(p<n)out[p++]=x&255;}if(base64(out)!==s)throw Error("noncanonical base64");return out;}
 function utf8(a){let out="",part=[];for(let i=0;i<a.length;){const x=a[i++];let c,n,min;if(x<128){c=x;n=0;min=0;}else if(x>=194&&x<=223){c=x&31;n=1;min=128;}else if(x>=224&&x<=239){c=x&15;n=2;min=2048;}else if(x>=240&&x<=244){c=x&7;n=3;min=65536;}else throw Error("invalid UTF8 prefix");if(i+n>a.length)throw Error("short UTF8");for(let k=0;k<n;k++){const b=a[i++];if((b&192)!==128)throw Error("invalid UTF8 continuation");c=(c<<6)|(b&63);}if(c<min||c>0x10ffff||c>=0xd800&&c<=0xdfff)throw Error("noncanonical UTF8");part.push(String.fromCodePoint(c));if(part.length===4096){out+=part.join("");part=[];}}return out+part.join("");}
 function strict(s){let i=0;const ws=()=>{while(i<s.length&&/[\t\n\r ]/.test(s[i]))i++;};function value(depth){if(depth>60)throw Error("JSON nesting");ws();const c=s[i];if(c==='"'){const start=i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')return JSON.parse(s.slice(start,i));}throw Error("unclosed JSON string");}if(c==="{"){i++;const o=Object.create(null),seen=new Set();ws();if(s[i]==="}"){i++;return o;}while(true){ws();if(s[i]!=='"')throw Error("JSON key");const k=value(depth+1);if(seen.has(k))throw Error("duplicate JSON key");seen.add(k);ws();if(s[i++]!==":")throw Error("JSON colon");o[k]=value(depth+1);ws();const end=s[i++];if(end==="}")return o;if(end!==",")throw Error("JSON object separator");}}if(c==="["){i++;const a=[];ws();if(s[i]==="]"){i++;return a;}while(true){a.push(value(depth+1));ws();const end=s[i++];if(end==="]")return a;if(end!==",")throw Error("JSON array separator");}}for(const [t,v]of[["true",true],["false",false],["null",null]])if(s.startsWith(t,i)){i+=t.length;return v;}const m=s.slice(i).match(/^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/);if(m){i+=m[0].length;const n=Number(m[0]);if(!Number.isFinite(n))throw Error("nonfinite JSON");return n;}throw Error("bad JSON value");}const v=value(0);ws();if(i!==s.length)throw Error("trailing JSON");return v;}
 function canonical(x){const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;return JSON.stringify(sort(x),null,2)+"\n";}
 return{base64,unbase64,utf8,strict,canonical};
}

function makeArchiveCodec() {
 function crc32(bytes){let crc=0xffffffff;for(const value of bytes){crc^=value;for(let i=0;i<8;i++)crc=(crc>>>1)^(crc&1?0xedb88320:0);}return(crc^0xffffffff)>>>0;}
 function gunzip(input,limit=32*1024*1024){
  if(input.length<18||input[0]!==31||input[1]!==139||input[2]!==8||input[3]!==0)throw Error("noncanonical gzip header");
  const def=input.subarray(10,input.length-8);let bit=0;
  const read=n=>{if(bit+n>def.length*8)throw Error("truncated deflate");let v=0;for(let i=0;i<n;i++,bit++)v|=((def[bit>>>3]>>>(bit&7))&1)<<i;return v;};
  const build=lens=>{const count=new Array(16).fill(0);for(const n of lens){if(!Number.isInteger(n)||n<0||n>15)throw Error("bad Huffman length");count[n]++;}let left=1;for(let bits=1;bits<=15;bits++){left=(left<<1)-count[bits];if(left<0)throw Error("oversubscribed Huffman code");}const next=new Array(16).fill(0),maps=Array.from({length:16},()=>new Map());let code=0;for(let bits=1;bits<=15;bits++){code=(code+(bits===1?0:count[bits-1]))<<1;next[bits]=code;}let max=0;for(let symbol=0;symbol<lens.length;symbol++){const n=lens[symbol];if(n){maps[n].set(next[n]++,symbol);max=Math.max(max,n);}}return{maps,max};};
  const decode=t=>{let code=0;for(let n=1;n<=t.max;n++){code=(code<<1)|read(1);if(t.maps[n].has(code))return t.maps[n].get(code);}throw Error("invalid Huffman symbol");};
  const output=[];const put=x=>{if(output.length>=limit)throw Error("inflated size cap");output.push(x);};
  const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  const le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
  const db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
  const de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
  let final=0;
  while(!final){
   final=read(1);const type=read(2);
   if(type===0){bit=Math.ceil(bit/8)*8;const n=read(16),inverse=read(16);if((n^0xffff)!==inverse)throw Error("stored-block length");for(let i=0;i<n;i++)put(read(8));continue;}
   if(type===3)throw Error("reserved deflate block");
   let lt,dt;
   if(type===1){const l=Array.from({length:288},(_,s)=>s<144?8:s<256?9:s<280?7:8);lt=build(l);dt=build(new Array(32).fill(5));}
   else{
    const nl=read(5)+257,nd=read(5)+1,nc=read(4)+4;
    if(nl>286||nd>32)throw Error("dynamic Huffman counts");
    const canonicalOrder=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
    const cl=new Array(19).fill(0);for(let i=0;i<nc;i++)cl[canonicalOrder[i]]=read(3);
    const ct=build(cl),lens=[];
    while(lens.length<nl+nd){
     const v=decode(ct);
     if(v<=15)lens.push(v);
     else{let n,value;if(v===16){if(!lens.length)throw Error("repeat without prior length");n=read(2)+3;value=lens.at(-1);}else if(v===17){n=read(3)+3;value=0;}else if(v===18){n=read(7)+11;value=0;}else throw Error("bad code length symbol");if(lens.length+n>nl+nd)throw Error("Huffman repeat overflow");for(let i=0;i<n;i++)lens.push(value);}
    }
    if(lens[256]===0)throw Error("missing deflate terminator");lt=build(lens.slice(0,nl));dt=build(lens.slice(nl));
   }
   while(true){const symbol=decode(lt);if(symbol<256){put(symbol);continue;}if(symbol===256)break;if(symbol>285)throw Error("reserved length code");const idx=symbol-257,length=lb[idx]+read(le[idx]),ds=decode(dt);if(ds>29)throw Error("reserved distance code");const distance=db[ds]+read(de[ds]);if(distance>output.length)throw Error("invalid backreference");for(let i=0;i<length;i++)put(output[output.length-distance]);}
  }
  if(Math.ceil(bit/8)!==def.length)throw Error("trailing deflate payload");
  while(bit<def.length*8)if(read(1)!==0)throw Error("nonzero deflate padding");
  const bytes=Uint8Array.from(output),u32=p=>(input[p]|input[p+1]<<8|input[p+2]<<16|input[p+3]<<24)>>>0;
  if(u32(input.length-4)!==bytes.length||u32(input.length-8)!==crc32(bytes))throw Error("gzip trailer CRC32/size mismatch");
  return bytes;
 }
 function untar(data,utf8,limit=1000){
  if(data.length%512)throw Error("tar alignment");
  const ascii=a=>Array.from(a).map(x=>String.fromCharCode(x)).join("");
  const str=a=>{const z=a.indexOf(0);const b=z<0?a:a.subarray(0,z);if(z>=0&&a.subarray(z).some(x=>x!==0))throw Error("nonzero tar string padding");return utf8(b);};
  const octal=a=>{const s=ascii(a).replace(/[\0 ]+$/,"").replace(/^ +/,"");if(!/^[0-7]+$/.test(s))throw Error("non-octal tar number");return parseInt(s,8);};
  const safe=name=>typeof name==="string"&&name&&name.length<=4096&&!name.startsWith("/")&&!name.includes("\\")&&!name.includes(":")&&!/[\x00-\x1f\x7f]/.test(name)&&name.split("/").every(x=>x&&x!=="."&&x!=="..");
  const files=[];let pos=0,pending=null,ended=false;
  while(pos<data.length){
   const head=data.subarray(pos,pos+512);pos+=512;
   if(head.every(x=>x===0)){if(pending||data.length-pos<512||data.subarray(pos).some(x=>x!==0))throw Error("incomplete tar terminator");ended=true;break;}
   let sum=0;for(let i=0;i<512;i++)sum+=i>=148&&i<156?32:head[i];if(octal(head.subarray(148,156))!==sum)throw Error("tar header checksum");
   if(str(head.subarray(257,263))!=="ustar"||ascii(head.subarray(263,265))!=="00")throw Error("unexpected tar format");
   const size=octal(head.subarray(124,136));if(size>16*1024*1024||pos+size>data.length)throw Error("tar member size cap");
   const body=data.slice(pos,pos+size);pos+=Math.ceil(size/512)*512;
   const type=head[156],prefix=str(head.subarray(345,500)),base=str(head.subarray(0,100));
   if(type===120){
    if(pending)throw Error("consecutive PAX path overrides");let at=0,fields={};
    while(at<body.length){let space=at;while(space<body.length&&body[space]!==32)space++;const digits=ascii(body.subarray(at,space));if(!/^[1-9][0-9]*$/.test(digits))throw Error("invalid PAX length");const n=Number(digits);if(!Number.isSafeInteger(n)||n<=space-at+2||at+n>body.length||body[at+n-1]!==10)throw Error("PAX record boundary");const text=utf8(body.subarray(space+1,at+n-1)),eq=text.indexOf("=");if(eq<=0)throw Error("PAX assignment");const key=text.slice(0,eq);if(key!=="path"||Object.hasOwn(fields,key))throw Error("unexpected PAX field");fields[key]=text.slice(eq+1);at+=n;}
    if(!safe(fields.path))throw Error("unsafe PAX path");pending=fields;continue;
   }
   if(type!==0&&type!==48)throw Error("non-regular tar member");
   const name=pending?.path??(prefix?prefix+"/"+base:base);pending=null;
   if(!safe(name)||files.some(x=>x.path===name))throw Error("unsafe/duplicate tar path");
   if(octal(head.subarray(100,108))!==0o644||octal(head.subarray(108,116))!==0||octal(head.subarray(116,124))!==0||octal(head.subarray(136,148))!==0||str(head.subarray(265,297))!==""||str(head.subarray(297,329))!=="")throw Error("noncanonical regular tar metadata");
   if(files.length>=limit)throw Error("tar member count cap");
   files.push({path:name,bytes:body});
  }
  if(!ended)throw Error("missing tar terminator");return files;
 }
 return{crc32,gunzip,untar};
}

function decodeCompactFrames(input) {
 const h=makeHashes(),c=makeCodec(),checks=[];
 const need=(v,m)=>{checks.push({check:m,passed:!!v});if(!v)throw Error(m);};
 const equal=(a,b)=>c.canonical(a)===c.canonical(b);
 const keys=(x,n)=>equal(Object.keys(x).sort(),[...n].sort());
 const req=input.request,b=input.binding,run=c.strict(input.run),jobs=c.strict(input.jobs),arts=c.strict(input.artifacts);
 need(run.id===b.run_id&&run.run_attempt===b.attempt&&run.workflow_id===b.workflow_id&&run.head_sha===b.activation_commit,"actual hosted run identities");
 need(run.status==="completed"&&run.conclusion==="success"&&run.event==="push","actual hosted run terminal success");
 need(run.path===b.workflow_path&&run.head_branch===req.branch&&run.repository.full_name===req.repository&&run.head_repository.full_name===req.repository,"actual hosted workflow/repository/branch");
 need(jobs.total_count===1&&jobs.jobs.length===1,"one complete hosted job");
 const job=jobs.jobs[0];
 need(job.id===b.job_id&&job.run_id===b.run_id&&job.run_attempt===b.attempt&&job.head_sha===b.activation_commit&&job.name===b.job_name,"actual hosted job identity");
 need(job.status==="completed"&&job.conclusion==="success"&&job.labels.length===1&&job.labels[0]==="ubuntu-24.04","actual hosted job success and runner");
 need(job.steps.every(x=>x.status==="completed"&&["success","skipped"].includes(x.conclusion)),"no failed hosted steps");
 need(arts.total_count===1&&arts.artifacts.length===1,"one complete retained hosted artifact");
 const artifact=arts.artifacts[0];
 need(artifact.workflow_run.id===b.run_id&&artifact.workflow_run.head_sha===b.activation_commit&&artifact.expired===false&&/^sha256:[0-9a-f]{64}$/.test(artifact.digest)&&Number.isSafeInteger(artifact.size_in_bytes)&&artifact.size_in_bytes>0,"retained hosted artifact identity");
 need(input.logs.length<=12*1024*1024,"bounded complete job log");
 const events=[];
 for(const[lineIndex,line]of input.logs.split("\n").entries()){
  if(!line.includes("DF99_PACKAGE_"))continue;
  const m=line.match(/^\uFEFF?\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z (DF99_PACKAGE_BEGIN|DF99_PACKAGE_CHUNK|DF99_PACKAGE_END) (.*)\r?$/);
  need(!!m,"canonical timestamped package frame at line "+lineIndex);
  events.push({kind:m[1],value:c.strict(m[2]),line:lineIndex});
 }
 need(events.length>=2&&events[0].kind==="DF99_PACKAGE_BEGIN"&&events.at(-1).kind==="DF99_PACKAGE_END","unique ordered package boundaries");
 need(events.filter(x=>x.kind==="DF99_PACKAGE_BEGIN").length===1&&events.filter(x=>x.kind==="DF99_PACKAGE_END").length===1&&events.slice(1,-1).every(x=>x.kind==="DF99_PACKAGE_CHUNK"),"exact one BEGIN and END, only enclosed chunks");
 const manifest=events[0].value,end=events.at(-1).value;
 need(keys(manifest,["schema","host","original_artifact","actual_reader_report","files","chunk_characters"]),"exact manifest fields");
 need(manifest.schema===req.package_export.schema&&manifest.chunk_characters===req.package_export.base64_chunk_characters,"fixed export schema/chunk size");
 need(equal(manifest.original_artifact,req.source_artifact),"exact original source artifact");
 need(keys(manifest.host,["GITHUB_REPOSITORY","GITHUB_REF","GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_JOB","GITHUB_EVENT_NAME"]),"exact host identity fields");
 need(manifest.host.GITHUB_REPOSITORY===req.repository&&manifest.host.GITHUB_REF==="refs/heads/"+req.branch&&manifest.host.GITHUB_SHA===b.activation_commit&&manifest.host.GITHUB_RUN_ID===String(b.run_id)&&manifest.host.GITHUB_RUN_ATTEMPT===String(b.attempt)&&manifest.host.GITHUB_JOB==="authenticate"&&manifest.host.GITHUB_EVENT_NAME==="push","all actual host identifiers");
 need(Array.isArray(manifest.files)&&equal(manifest.files.map(x=>x.path),req.package_files),"exact ordered nine-file package whitelist");
 need(manifest.files.length===9&&new Set(manifest.files.map(x=>x.path)).size===9,"nine unique package paths");
 let total=0;
 for(const row of manifest.files){
  need(keys(row,["path","bytes","sha256","git_blob"])&&Number.isSafeInteger(row.bytes)&&row.bytes>0&&row.bytes<=req.package_export.per_file_max_bytes&&/^[0-9a-f]{64}$/.test(row.sha256)&&/^[0-9a-f]{40}$/.test(row.git_blob),"bounded package identity "+row.path);
  total+=row.bytes;
 }
 need(total<=req.package_export.total_max_bytes,"fixed total decoded-byte cap");
 need(keys(end,["manifest_sha256","files","total_bytes","complete"])&&end.complete===true&&end.files===9&&end.total_bytes===total&&end.manifest_sha256===h.sha256(c.canonical(manifest)),"complete END bound to canonical entire manifest");
 const payloads=[];
 let cursor=1;
 for(const row of manifest.files){
  const chars=4*Math.ceil(row.bytes/3),count=Math.ceil(chars/manifest.chunk_characters);
  let encoded="";
  for(let index=0;index<count;index++){
   const event=events[cursor++];
   need(event&&event.kind==="DF99_PACKAGE_CHUNK","expected chunk available");
   const chunk=event.value;
   need(keys(chunk,["path","index","chunks","data"])&&chunk.path===row.path&&chunk.index===index&&chunk.chunks===count&&typeof chunk.data==="string","unique ordered chunk identity "+row.path+"/"+index);
   const size=index===count-1?chars-index*manifest.chunk_characters:manifest.chunk_characters;
   need(chunk.data.length===size,"exact base64 chunk length "+row.path+"/"+index);
   encoded+=chunk.data;
  }
  const bytes=c.unbase64(encoded),actual=h.fp(bytes);
  need(equal(actual,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}),"decoded byte/SHA256/Git identity "+row.path);
  payloads.push({...row,content_base64:encoded,text:row.path.endsWith(".tar.gz")?null:c.utf8(bytes)});
 }
 need(cursor===events.length-1,"no extra, duplicate, missing or out-of-order chunks");
 const get=name=>payloads.find(x=>x.path===name);
 const completion=c.strict(get("COMPLETION.json").text);
 need(completion.schema==="e107-group657-success-recovery-v1"&&completion.status==="AUTHENTICATED_GROUP_SUCCESS_READY_FOR_DURABLE_RECORD","actual successful compact completion");
 need(completion.run_id===req.source_run.id&&completion.attempt===req.source_run.attempt&&completion.workflow_id===req.source_run.workflow_id&&completion.job_id===req.source_run.job_id&&completion.activation_commit===req.source_run.activation_commit&&completion.artifact_id===req.source_artifact.id&&completion.artifact_bytes===req.source_artifact.bytes&&completion.artifact_sha256===req.source_artifact.sha256,"complete original source binding");
 need(completion.actual_reader_sha256===req.reader_sha256&&equal(completion.actual_new_report,manifest.actual_reader_report),"actual immutable reader/new report binding");
 need(completion.new_lean_execution===false&&completion.root_problem_proved===false&&completion.all_990_canonical_leaves_proved===false&&completion.publication_performed===false,"bounded exact finite scope");
 need(equal(completion.case_interval_half_open,[657,716])&&completion.exact_closed_declaration.term==="E107Group657Df99.closed"&&completion.exact_closed_declaration.type==="OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2_H3_R2.H2","literal no-premise Group657 conclusion");
 need(equal(completion.counts,{stock:7,native_compiler:17,independent_kernel:17,exact_types:21,public_axiom_reports:37,raw_commands:41,raw_streams_and_resources:123,trusted_inputs:109}),"exact actual finite gate inventory");
 const archive=get("authenticated-evidence.tar.gz");
 need(equal(completion.evidence_archive,{bytes:archive.bytes,sha256:archive.sha256,git_blob:archive.git_blob}),"exact complete evidence archive");
 const inventory=c.strict(get("PACKAGE_INVENTORY.json").text);
 need(Array.isArray(inventory)&&inventory.length===7&&new Set(inventory.map(x=>x.path)).size===7,"complete package inventory");
 for(const row of inventory){const file=get(row.path);need(!!file&&equal(row,{path:file.path,bytes:file.bytes,sha256:file.sha256,git_blob:file.git_blob}),"package inventory binds "+row.path);}
 const sums=get("SHA256SUMS").text.trimEnd().split("\n"),sumNames=[];
 need(sums.length===8,"complete package checksums");
 for(const line of sums){const m=line.match(/^([0-9a-f]{64})  ([A-Za-z0-9_.-]+)$/);need(!!m,"canonical checksum row");const file=get(m[2]);need(!!file&&m[1]===file.sha256&&file.path!=="SHA256SUMS","checksum file identity");sumNames.push(m[2]);}
 need(new Set(sumNames).size===8&&equal(sumNames.sort(),req.package_files.filter(x=>x!=="SHA256SUMS").sort()),"every other package file checksummed exactly once");
 const packaging=c.strict(get("bounded-confirmation.json").text);
 need(packaging.passed===true&&packaging.failed_checks===0&&packaging.checks===packaging.check_log.length&&packaging.check_log.every(x=>x.passed===true),"actual complete successful bounded packaging check log");
 need(equal(packaging.actual_new_report,manifest.actual_reader_report)&&packaging.actual_reader_sha256===req.reader_sha256&&packaging.actual_report_bytes_preserved===true&&packaging.raw_original_bytes_preserved===true&&packaging.new_lean_execution===false,"bounded packager report/source fidelity");
 const evidence=c.strict(get("EVIDENCE_MANIFEST.json").text);
 need(evidence.length===completion.evidence_files&&evidence.reduce((s,x)=>s+x.bytes,0)===completion.evidence_uncompressed_bytes,"complete inner evidence inventory");
 const reportRow=evidence.find(x=>x.path==="independent-audit.json");
 need(reportRow&&equal({bytes:reportRow.bytes,sha256:reportRow.sha256,git_blob:reportRow.git_blob},manifest.actual_reader_report),"inner report exact identity");
 return {schema:"e107-group657-complete-log-frame-decode-v1",frame_checks:checks.length,failed_checks:0,check_log:checks,manifest,end,completion,packaging,evidence_manifest:evidence,payloads,host_artifact:artifact,raw_logs:h.fp(input.logs),actual_inner_report_bytes_authenticated:false,scope_release_allowed:false};
}

function confirmGroup657Inner(input) {
 const h=makeHashes(),c=makeCodec(),a=makeArchiveCodec(),checks=[];
 const need=(v,k)=>{checks.push({check:k,passed:!!v});if(!v)throw Error(k);};
 const same=(x,y)=>c.canonical(x)===c.canonical(y),map=Object.fromEntries(input.files.map(x=>[x.path,x]));
 const data=p=>{need(!!map[p],"member present "+p);return c.unbase64(map[p].content_base64);};
 const obj=p=>c.strict(c.utf8(data(p))),r=obj("independent-audit.json"),req=input.source_request,hostreq=input.host_request,binding=input.binding;
 need(r.auditor_sha256===hostreq.reader_sha256,"unchanged exact actual authenticator");
 need(Number.isSafeInteger(r.checks)&&r.checks>10000&&r.failed_checks===0&&r.failure===null,"actual complete finite check-log acceptance");
 for(const k of["complete","external_artifact_authenticated","stock_sequence_accepted","strict_native_sequence_accepted","group657_closed","full_zip_inventory_authenticated","all_result_checksums_authenticated"])need(r[k]===true,"actual acceptance "+k);
 for(const k of["new_lean_execution","root_problem_proved","all_990_canonical_leaves_proved","publication_performed"])need(r[k]===false,"scope boundary "+k);
 for(const[k,v]of Object.entries({run_id:49222780031,attempt:1,head_sha:"aa9e66dfae21b9dabf6a29ac703c0dd899a1630a",job_id:151428024870,artifact_id:16724652564,artifact_bytes:45887534,artifact_sha256:hostreq.source_artifact.sha256,stock_stages:7,strict_compiler_passes:17,independent_kernel_passes:17,exact_type_checks:21,source_positioned_audit_messages:74,raw_command_receipts:41,raw_streams_and_resources:123,trusted_files:109}))need(r[k]===v,"fixed report field "+k);
 const execution=obj("authenticator-execution.json");
 need(execution.completed===true&&execution.exit_code===0&&execution.timed_out===false&&execution.seconds>0,"actual captured reader exit");
 need(execution.host.GITHUB_SHA===binding.activation_commit&&execution.host.GITHUB_RUN_ID===String(binding.run_id)&&execution.host.GITHUB_RUN_ATTEMPT==="1","actual reader execution host");
 need(execution.reader_sha256===hostreq.reader_sha256&&execution.original_artifact_sha256===hostreq.source_artifact.sha256&&execution.new_lean_execution===false,"actual execution inputs");
 need(data("authenticate.stderr").length===0,"actual empty reader stderr");
 for(const k of["stdout","stderr"])need(h.sha256(data("authenticate."+k))===execution[k+"_sha256"],"actual reader "+k);
 need(same(obj("authenticate.stdout"),Object.fromEntries(["status","complete","external_artifact_authenticated","failure","checks"].map(k=>[k,r[k]]))),"actual reader stdout agrees with full report");
 for(const k of["run-final.json","jobs-final.json","artifact.json"])need(h.sha256(data("metadata/"+k))===r.metadata_sha256[k],"fresh original metadata "+k);
 const originalRun=obj("metadata/run-final.json"),originalJobs=obj("metadata/jobs-final.json"),originalArt=obj("metadata/artifact.json");
 need(originalRun.id===49222780031&&originalRun.head_sha===hostreq.source_run.activation_commit&&originalRun.run_attempt===1&&originalRun.workflow_id===453053233&&originalRun.status==="completed"&&originalRun.conclusion==="success","original successful run identity");
 need(originalJobs.total_count===1&&originalJobs.jobs[0].id===151428024870&&originalJobs.jobs[0].head_sha===originalRun.head_sha&&originalJobs.jobs[0].status==="completed"&&originalJobs.jobs[0].conclusion==="success","original successful job identity");
 need(originalArt.id===16724652564&&originalArt.digest==="sha256:"+hostreq.source_artifact.sha256&&originalArt.size_in_bytes===45887534&&originalArt.expired===false,"original ZIP external identity");
 const prefix="authenticated-text/",summary=obj(prefix+"summary.json");
 need(h.sha256(data(prefix+"summary.json"))===r.summary_sha256&&summary.complete===true&&summary.failure===null&&summary.group657_closed===true,"actual original driver summary");
 need(same(summary.candidate_sources,req.stages)&&same(summary.validation_sources,req.validation_sources)&&same(summary.scope,req.scope),"exact source/scope inventory");
 need(same(summary.inputs_before,summary.inputs_after)&&Object.keys(summary.inputs_before).length===109,"109 unchanged original trusted inputs");
 need(same(summary.runtime,obj(prefix+"runtime.json")),"actual original runtime");
 for(const k of["compiler_sha256","lake_sha256","leanchecker_sha256","lake_manifest_sha256","mathlib_commit"])need(summary.runtime[k]===req.runtime[k],"original runtime "+k);
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 need(r.public_axiom_reports.length===37&&r.public_axiom_reports.every(x=>x.axioms.every(y=>allowed.has(y))),"37 actual standard-only public axiom reports");
 need(same(r.public_axiom_reports.map(x=>x.name),req.audits.flatMap(x=>x.axiom_names)),"exact ordered public names");
 const fullLog=c.strict(c.utf8(a.gunzip(data(prefix+"authentication-checks.json.gz"))));
 need(fullLog.length===r.checks&&fullLog.every(x=>x.passed===true),"complete actual passing check log with exact report count");
 need(h.sha256(data(prefix+"authentication-checks.json.gz"))===r.checks_log_sha256,"authentication log checksum");
 const originals=obj(prefix+"text-identities.json");
 need(originals.length===r.retained_text_files&&new Set(originals.map(x=>x.path)).size===originals.length,"complete retained original-text inventory");
 for(const row of originals)need(same(h.fp(data(prefix+row.path)),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob}),"original artifact text unchanged "+row.path);
 for(const[name,key]of[["full-zip-member-identities.json.gz","full_zip_inventory_sha256"],["zip-entry-inventory.json.gz","zip_entry_inventory_sha256"],["member-identities.json.gz","member_inventory_sha256"]])need(h.sha256(data(prefix+name))===r[key],"full original inventory checksum "+name);
 need(summary.commands.length===41&&new Set(summary.commands.map(x=>x.label)).size===41,"41 actual commands");
 for(const command of summary.commands){
  need(same(obj(prefix+"raw/"+command.label+".json"),command),"actual command receipt "+command.label);
  need(command.completed===true&&command.exit_code===0&&typeof command.seconds==="number"&&Number.isFinite(command.seconds)&&command.seconds>0,"successful measured command "+command.label);
  for(const suffix of["stdout","stderr","resources"]){const path="raw/"+command.label+"."+suffix;need(command[suffix]===path&&h.sha256(data(prefix+path))===command[suffix+"_sha256"],"actual raw stream "+path);}
  const resources=c.utf8(data(prefix+command.resources));
  need((resources.match(/^\s*Exit status: 0\s*$/gm)||[]).length===1,"actual GNU time exit "+command.label);
  const rss=resources.match(/^\s*Maximum resident set size \(kbytes\): ([0-9]+)\s*$/m);need(!!rss&&Number(rss[1])>0,"actual original measured RSS "+command.label);
 }
 for(const row of req.stages){
  const state=summary.stock[row.id],verdict=obj(prefix+"stock/"+row.id+"/verdict.json");
  need(state.accepted===true&&verdict.ok===true&&verdict.errors.length===0&&same(verdict,state.verdict),"actual accepted stock verdict "+row.id);
  need(Object.entries(row.expected).every(([k,v])=>same(verdict[k],v))&&(verdict.hypotheses??[]).length===row.hypothesis_count,"exact original stock contract "+row.id);
  need(state.axioms.every(x=>allowed.has(x)),"stock standard axioms "+row.id);
 }
 need(Object.keys(summary.native).length===17&&Object.keys(summary.native_canonical_inputs).length===6,"17 native modules and six genuine canonical inputs");
 for(const[module,state]of Object.entries(summary.native)){
  need(state.complete===true&&state.compiler.completed===true&&state.compiler.exit_code===0&&state.kernel.completed===true&&state.kernel.exit_code===0,"actual strict compiler/kernel pair "+module);
  need(c.utf8(data(prefix+state.kernel.stdout)).trim()==="replaying "+module&&data(prefix+state.kernel.stderr).length===0&&data(prefix+state.compiler.stderr).length===0,"actual clean independent replay "+module);
 }
 return{schema:"e107-group657-inner-evidence-confirmation-v1",session:"sess-20261214-0410-df99",checks:checks.length,failed_checks:0,check_log:checks,inner_files_authenticated:input.files.length,full_tar_crc_and_member_sha256_verified:true,actual_reader_report:h.fp(data("independent-audit.json")),actual_reader_checks:r.checks,actual_packager_checks:input.packager_checks,actual_host_binding:binding,source_artifact:hostreq.source_artifact,new_lean_execution:false,group657_closed:true,root_problem_proved:false,publication_performed:false,scope_release_condition:"Durable guarded publication and exact path/blob readback; original authors and all peer scopes preserved."};
}

if (typeof module !== 'undefined') module.exports = { makeHashes, makeCodec, makeArchiveCodec, decodeCompactFrames, confirmGroup657Inner };
