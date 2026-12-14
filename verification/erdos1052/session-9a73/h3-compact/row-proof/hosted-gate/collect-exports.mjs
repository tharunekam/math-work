/* Session sess-20261214-0600-9a73. Pure offline log decoder; performs no network or repository action. */

export function utf8Bytes(s) {
 const out=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return out;
}

export function sha256Bytes(input) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const a=Array.from(input),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);
 const hi=Math.floor(n/536870912),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)a.push((lo>>>(8*i))&255);
 const R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let p=0;p<a.length;p+=64){const w=new Array(64);for(let i=0;i<16;i++)w[i]=((a[p+4*i]<<24)|(a[p+4*i+1]<<16)|(a[p+4*i+2]<<8)|a[p+4*i+3])>>>0;
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))>>>0;}
  let [b,c,d,e,f,g,h,j]=H;
  for(let i=0;i<64;i++){const t1=(j+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[i]+w[i])>>>0;const t2=((R(b,2)^R(b,13)^R(b,22))+((b&c)^(b&d)^(c&d)))>>>0;j=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=b;b=(t1+t2)>>>0;}
  const v=[b,c,d,e,f,g,h,j];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;
 }return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}

export function base64Bytes(s){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw new Error("Invalid base64");
 const out=[];for(let i=0;i<s.length;i+=4){const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]);const c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);const n=(a<<18)|(b<<12)|(c<<6)|d;out.push((n>>16)&255);if(s[i+2]!=="=")out.push((n>>8)&255);if(s[i+3]!=="=")out.push(n&255);}return out;
}

export function utf8Text(a){
 let out="";for(let i=0;i<a.length;){const b=a[i++];let c,n;if(b<128){out+=String.fromCharCode(b);continue;}if(b>=194&&b<224){c=b&31;n=1;}else if(b<240&&b>=224){c=b&15;n=2;}else if(b>=240&&b<245){c=b&7;n=3;}else throw new Error("Invalid UTF8 leader");if(i+n>a.length)throw new Error("Truncated UTF8");const min=n===1?128:n===2?2048:65536;for(let j=0;j<n;j++){const q=a[i++];if(q<128||q>191)throw new Error("Invalid UTF8 tail");c=(c<<6)|(q&63);}if(c<min||c>1114111||(c>=55296&&c<=57343))throw new Error("Invalid UTF8 scalar");out+=String.fromCodePoint(c);}return out;
}

export function parseGateExports(logs,sha256Bytes,base64Bytes,utf8Text){
 const records=[];
 for(const line of logs.split(/\r?\n/)){
  const m=line.match(/^(?:\d{4}-\d{2}-\d{2}T\S+\s+)?ROW8419A73_EXPORT (\{.*\})$/);
  if(m)records.push(JSON.parse(m[1]));
 }
 if(!records.length)throw new Error("No gate export records");
 const groups=new Map();
 for(const r of records){
  if(typeof r.path!=="string"||r.path.startsWith("/")||r.path.split("/").includes("..")||r.encoding!=="base64"||r.compression!==null||!Number.isInteger(r.bytes)||r.bytes<0||!Number.isInteger(r.part)||!Number.isInteger(r.parts)||r.part<1||r.part>r.parts||!Number.isInteger(r.parts)||r.parts<1||!/^[0-9a-f]{64}$/.test(r.sha256))throw new Error("Invalid export metadata");
  let g=groups.get(r.path);if(!g){g={path:r.path,bytes:r.bytes,sha256:r.sha256,parts:r.parts,chunks:new Map()};groups.set(r.path,g);}
  if(g.bytes!==r.bytes||g.sha256!==r.sha256||g.parts!==r.parts||g.chunks.has(r.part))throw new Error("Inconsistent or duplicate export");
  const b=base64Bytes(r.base64);if(b.length>12000)throw new Error("Oversized export chunk");g.chunks.set(r.part,b);
 }
 const files=[];
 for(const g of groups.values()){
  if(g.chunks.size!==g.parts)throw new Error("Incomplete export "+g.path);
  const b=[];for(let i=1;i<=g.parts;i++)b.push(...g.chunks.get(i));if(b.length!==g.bytes||sha256Bytes(b)!==g.sha256)throw new Error("Export content mismatch "+g.path);
  files.push({path:g.path,bytes:b.length,sha256:g.sha256,content:utf8Text(b)});
 }
 const indexFile=files.find(f=>f.path==="critical-export-index.json");
 if(indexFile){const index=JSON.parse(indexFile.content);if(index.format!=="raw-base64-utf8-v1"||index.compression!==null||index.chunk_bytes!==12000)throw new Error("Unexpected export index");
  const expected=new Map(index.files.map(f=>[f.path,f]));if(expected.size!==index.files.length||files.length!==expected.size+1)throw new Error("Export inventory cardinality");
  for(const f of files){if(f.path===indexFile.path)continue;const e=expected.get(f.path);if(!e||e.bytes!==f.bytes||e.sha256!==f.sha256)throw new Error("Export index mismatch "+f.path);}
 }
 return {records:records.length,files,indexPresent:!!indexFile};
}

export function collectGateLogs(logs) { return parseGateExports(logs, sha256Bytes, base64Bytes, utf8Text); }
