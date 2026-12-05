// Reproduce the independent complete finite search and verify its match to the physical case receipts.
import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {inflateRawSync,gunzipSync} from "node:zlib";
import {join} from "node:path";
function intervalCensus(n,want,caps,firstOnly,output){
 const power=Array.from({length:n},(_,i)=>2**i),seenLow=Array(n),seenHigh=Array(n),pairs=Array.from({length:n},()=>[]);
 for(let depth=0;depth<n;depth++){
   seenLow[depth]=depth<32?1<<depth:0;
   seenHigh[depth]=depth<32?0:1<<(depth-32);
   for(let step=1;2*step<=depth&&depth+step<n;step++){
     const x=depth-step,y=depth-2*step,end=depth+step;
     pairs[depth].push([((x<32?1<<x:0)|(y<32?1<<y:0)),((x>=32?1<<(x-32):0)|(y>=32?1<<(y-32):0)),end<32?1<<end:0,end>=32?1<<(end-32):0]);
   }
 }
 let nodes=0,solutions=0,witness=null;
 function visit(i,remain,lo,hi,denyLo,denyHi,m){
   nodes++;
   if(remain===0){solutions++;if(witness===null)witness=m;if(output)output(m);return firstOnly;}
   if(i===n||(i>0&&caps[n-i]<remain))return false;
   if(visit(i+1,remain,lo,hi,denyLo,denyHi,m))return true;
   if((denyLo&seenLow[i])||(denyHi&seenHigh[i]))return false;
   let d0=denyLo,d1=denyHi;
   for(const z of pairs[i])if((lo&z[0])===z[0]&&(hi&z[1])===z[1]){d0|=z[2];d1|=z[3];}
   return visit(i+1,remain-1,lo|seenLow[i],hi|seenHigh[i],d0,d1,m+power[n-1-i]);
 }
 visit(0,want,0,0,0,0,0);
 return {n,want,nodes,solutions,witness};
}
function exactCaps(max){
 const caps=[0],results=[];
 for(let n=1;n<=max;n++){
   const tested=intervalCensus(n,caps[n-1]+1,caps,true);
   caps.push(caps[n-1]+(tested.solutions?1:0));
   const witness=tested.witness??(n>1?results[n-2].attained:0);
   const m=BigInt(witness);
   if(m>=1n<<BigInt(n)||m.toString(2).split("1").length-1!==caps[n])throw Error("witness weight");
   for(let step=1n;3n*step<BigInt(n);step++)if(m&(m>>step)&(m>>(2n*step))&(m>>(3n*step)))throw Error("progression");
   results.push({...tested,maximum:caps[n],attained:witness});
 }
 return {caps,results};
}

function replay23(costs,changes,masks,caps){
 const bank=[];for(const [width,cap] of [[4,3],[12,8],[18,11],[24,14],[30,18],[32,18],[45,24]])
  for(let step=1;(width-1)*step<90;step++)for(let a=0;a+(width-1)*step<90;a++)bank.push([a,step,width,cap]);
 const refined=new Map(changes),words=new Set(masks),stats={cases:0,splits:0,leaves:0,rows:0,widths:{}};
 if(words.size!==2892||costs.length!==2892||costs.some((q,i)=>q.mask!==masks[i]))throw Error("source coverage");
 function lift(t){if(t[0]==='s')return ['s',45+t[1],lift(t[2]),lift(t[3])];if(t[0]==='c')return ['l',0,[[...bank[t[1]],1]]];if(t[0]!=='l')throw Error("row opcode");return ['l',t[1],t[2].map(([i,w])=>[...bank[i],w])];}
 const bits=Array.from({length:90},(_,i)=>1n<<BigInt(i)),board=bits.map((_,i)=>i);
 function verify(t,yes,no){
  if(t[0]==='s'){const i=t[1];if(i<45||i>=90||!Number.isInteger(i)||(bits[i]&(yes|no)))throw Error("partition");stats.splits++;verify(t[2],yes|bits[i],no);verify(t[3],yes,no|bits[i]);return;}
  if(t[0]!=='l'||!Number.isInteger(t[1])||t[1]<0)throw Error("leaf");
  const den=t[1],coeff=new Uint32Array(90);let cost=0;
  for(const [a,d,w,c,times] of t[2]){
   if(![a,d,w,c,times].every(Number.isInteger)||a<0||d<=0||w<=0||a+(w-1)*d>=90||c<caps[w]||times<=0)throw Error("unsupported row");
   stats.widths[w]=(stats.widths[w]||0)+1;cost+=c*times;
   for(let j=0;j<w;j++)coeff[a+j*d]+=times;
  }
  let uncovered=0,credited=0;
  for(const i of board){if(!(no&bits[i]))uncovered+=Math.max(0,den-coeff[i]);if(yes&bits[i])credited+=Math.max(0,coeff[i]-den);}
  if(cost+uncovered>=41*den+credited)throw Error("nonclosing leaf");
  stats.leaves++;stats.rows+=t[2].length;
 }
 for(const c of costs){
  const m=BigInt(c.mask);if(m.toString(2).split("1").length-1!==23)throw Error("wrong size");
  for(let d=1n;d<15n;d++)if(m&(m>>d)&(m>>(2n*d))&(m>>(3n*d)))throw Error("forbidden prefix");
  const t=refined.has(c.mask)?lift(refined.get(c.mask)):['l',c.denominator,c.rows];
  verify(t,m,((1n<<45n)-1n)^m);stats.cases++;
 }
 return stats;
}
function auditExtreme(data,caps){
 const domain=Array.from({length:90},(_,i)=>i),bits=domain.map(i=>1n<<BigInt(i));
 const count=m=>{let n=0;while(m){m&=m-1n;n++;}return n;};
 return data.map(entry=>{
  const prefix=BigInt(entry.prefix),budget=entry.cap,word=prefix|(BigInt(entry.suffix)<<45n);
  if(count(prefix)!==24||count(word)!==budget)throw Error("wrong attained cardinality");
  for(let step=1n;3n*step<90n;step++)if(word&(word>>step)&(word>>(2n*step))&(word>>(3n*step)))throw Error("attaining progression");
  let leaves=0,nodes=0,charged=0;
  function verify(node,yes,no){
   nodes++;if(node[0]==='s'){const i=node[1];if(!Number.isInteger(i)||i<45||i>=90||((yes|no)&bits[i]))throw Error("bad partition");
    verify(node[2],yes|bits[i],no);verify(node[3],yes,no|bits[i]);return;}
   if(node[0]!=='l'||!Number.isInteger(node[1])||node[1]<=0)throw Error("invalid rational bound");
   const den=node[1],cover=new Uint16Array(90);let allowance=count(yes)*den;
   for(const [a,d,n,c,weight] of node[2]){
    if(!(a>=0&&d>0&&n>0&&a+(n-1)*d<90&&caps[n]<=c&&Number.isInteger(weight)&&weight>0))throw Error("unproved window");
    let occupied=0;for(let t=0;t<n;t++){const i=a+d*t;cover[i]+=weight;if(bits[i]&yes)occupied++;}
    allowance+=weight*(c-occupied);charged++;
   }
   for(const i of domain)if(!(bits[i]&(yes|no)))allowance+=Math.max(0,den-cover[i]);
   if(allowance>=den*(budget+1))throw Error("insufficient bound "+allowance+"/"+den+" for "+budget);
   leaves++;
  }
  verify(entry.certificate,prefix,((1n<<45n)-1n)^prefix);
  return {prefix:entry.prefix,maximum_total:budget,attained_suffix:entry.suffix,nodes,leaves,weighted_window_occurrences:charged};
 });
}
const sha=(b,alg="sha256")=>createHash(alg).update(b).digest("hex");
const textHash=xs=>sha(xs.join("\n")+"\n");
const read=relative=>JSON.parse(readFileSync(new URL(relative,import.meta.url)));
const [prior,output]=process.argv.slice(2);
if(!prior||!output)throw Error("usage: node audit-entire.mjs PINNED_W128_DIRECTORY OUTPUT.json");
const input=read("../erasures/progress21/all-35-hosted.json");
if(input.source!=="aac5caaa6609608d39e2edc33b784862dd4a69c2"||input.run!==47554689675||input.records.length!==35)throw Error("physical source");
for(const [k,parts,total] of [[21,32,8281508],[22,3,265779]]){
 const r=input.records.filter(q=>q.population===k).sort((a,b)=>a.lane-b.lane);
 if(r.length!==parts)throw Error("missing physical lane");
 for(const [j,q] of r.entries()){
  if(q.lane!==j||q.worker!==input.source||Number(q.run)!==input.run||q.first!==Math.floor(total*j/parts)||
     q.stop!==Math.floor(total*(j+1)/parts)||q.checked!==q.stop-q.first||q.nodes!==2*q.leaves-q.checked||
     q.suffix_bound!==40-k||q.formal_replay!=="pending")throw Error("incorrect physical partition");
 }
}
const cap=exactCaps(45),catalogues=[];
for(const k of [21,22,23,24,25]){
 const hasher=createHash("sha256"),bytes=Buffer.alloc(8),words=[];
 let previous=-1;
 const r=intervalCensus(45,k,cap.caps,false,m=>{
  if(m<=previous)throw Error("catalogue not strictly increasing");previous=m;
  bytes.writeBigUInt64LE(BigInt(m));hasher.update(bytes);if(k>=23)words.push(m);
 });
 r.binary_sha256=hasher.digest("hex");if(k>=23)r.catalogue=words;
 if(k<=22){
  if(input.totals[k].checked!==r.solutions||input.records.some(q=>q.population===k&&q.catalogue_sha256!==r.binary_sha256))throw Error("catalogue identity mismatch");
 }
 catalogues.push(r);
}
const zip=readFileSync(join(prior,"adaptive/beyond48/family23.zip"));
if(sha(Buffer.concat([Buffer.from("blob "+zip.length+"\0"),zip]),"sha1")!=="6bcad1323be092c2a6788d410e2c672236ca67c9")throw Error("original ZIP identity");
let end=zip.length-22;
while(end>=Math.max(0,zip.length-65557)&&zip.readUInt32LE(end)!==0x06054b50)end--;
if(end<0||zip.readUInt16LE(end+4)||zip.readUInt16LE(end+6))throw Error("invalid ZIP");
const members=new Map();let pos=zip.readUInt32LE(end+16);
for(let j=0;j<zip.readUInt16LE(end+10);j++){
 if(zip.readUInt32LE(pos)!==0x02014b50)throw Error("directory");
 const method=zip.readUInt16LE(pos+10),length=zip.readUInt32LE(pos+20),size=zip.readUInt32LE(pos+24),
       n=zip.readUInt16LE(pos+28),extra=zip.readUInt16LE(pos+30),note=zip.readUInt16LE(pos+32),
       off=zip.readUInt32LE(pos+42),name=zip.subarray(pos+46,pos+46+n).toString();
 if(zip.readUInt16LE(pos+8)&1||members.has(name)||zip.readUInt32LE(off)!==0x04034b50)throw Error("member");
 const begin=off+30+zip.readUInt16LE(off+26)+zip.readUInt16LE(off+28),compressed=zip.subarray(begin,begin+length);
 const raw=method===0?compressed:method===8?inflateRawSync(compressed):null;
 if(!raw||raw.length!==size)throw Error("unsupported archive member");
 members.set(name,raw);pos+=46+n+extra+note;
}
const receipt=JSON.parse(members.get("family23-receipt.json").toString());
for(const [file,digest] of Object.entries(receipt.files))if(sha(members.get(file))!==digest)throw Error("member digest");
const costs=gunzipSync(members.get("size23-costs.jsonl.gz")).toString().trim().split("\n").map(JSON.parse),
      refined=gunzipSync(members.get("size23-refined.jsonl.gz")).toString().trim().split("\n").map(JSON.parse),
      masks=members.get("size23-masks.txt").toString().trim().split(/\s+/).map(Number);
const check23=replay23(costs,refined,masks,cap.caps),sorted=textHash(masks.slice().sort((a,b)=>a-b));
if(sorted!==textHash(catalogues.find(q=>q.want===23).catalogue))throw Error("original 23-point coverage");
const extremes=auditExtreme(read("../affine/contiguous-extrema.json"),cap.caps);
if(JSON.stringify(extremes.map(q=>q.prefix))!==JSON.stringify(catalogues.find(q=>q.want===24).catalogue))throw Error("24-point coverage");
const expected=read("./independent-whole-interval.json");
for(const [actual,original] of [[cap,expected.recursively_derived_caps],[catalogues,expected.complete_halves],[check23,expected.all23_native],[extremes,expected.all24_native]])
 if(JSON.stringify(actual)!==JSON.stringify(original))throw Error("stored integer receipt mismatch");
writeFileSync(output,JSON.stringify({actual_cap45:cap.caps[45],populations:catalogues.map(q=>[q.want,q.solutions]),physical_profiles:8547287,original23:check23,original24:extremes,catalogues:catalogues.map(q=>[q.want,q.binary_sha256]),native_complete:true,ordinary_lean_complete:false},null,2)+"\n");
console.log(JSON.stringify({all_native_cases_complete:true,ordinary_lean_complete:false,exit_status:0}));
