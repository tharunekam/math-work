/** Resume the reserved local native19 proof domains below original donor 7#1352. */
import fs from 'node:fs';
import path from 'node:path';
import { createHash } from 'node:crypto';
import { deflateSync } from 'node:zlib';
import { checkRequiredMark } from './native-prefix-projection.mjs';
import { verifyNativeCoordinateNode, verifyNativeCoordinateTree } from './verify-native-coordinate-tree.mjs';

const [data, dest, ...args] = process.argv.slice(2);
if (!data || !dest || !args.length) throw Error('Usage: node solve-native-residual.mjs DATA OUTPUT ID...');
const allowed = new Set([1410,1445,4442,1331,1446,3522,426,641,1117,1409,2114,2519,2623,1971,4257,4577,2954,771,1937,460,1303,4497,1273,1938,4499,4538,1969,2191,2597,2701,1274,2195,4259,643,529,2189,530,772,902,1411,1412,4579,3697,3698]);
const ids=args.map(Number);
if (new Set(ids).size!==ids.length || ids.some(i=>!allowed.has(i))) throw Error('Unreserved native case');
const hash=b=>createHash('sha256').update(b).digest('hex');
const raw=(name,sha)=>{const s=fs.readFileSync(path.join(data,name));if(hash(s)!==sha)throw Error('input digest '+name);return s;};
const N=2187,F=3481,L=N*F;
const labels=raw('classes.u32','00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981');
const lab=new Uint32Array(labels.buffer,labels.byteOffset,L),ring=Uint32Array.from({length:L},(_,i)=>i);
for(let k=0;k<L;k++)if(lab[k]!==k){const h=lab[k];ring[k]=ring[h];ring[h]=k;}
const flags=Uint8Array.from(raw('physical.u8','c3933c886b5a531fe7137cf8297b48a8df62116bb9cd65d4decfd1118bb4c45d'));
const negative=raw('negative.u8','96274a76c69ba4c3b7fbfc0ad3f0c7c54dc9ee226bf1cdfb72e7e7790b445c04');
const plus=new Uint16Array(N*N),opp=new Uint16Array(N),rep=new Uint16Array(N),small=new Uint8Array(81*81);
function add(a,b){let y=0,p=1;while(a||b){y+=p*((a%3+b%3)%3);p*=3;a=a/3|0;b=b/3|0;}return y;}
for(let i=0;i<81;i++)for(let j=0;j<81;j++)small[81*i+j]=add(i,j);
for(let i=0;i<N;i++){for(let j=0;j<N;j++)plus[i*N+j]=small[(i%81)*81+j%81]+81*small[(i/81|0)*81+(j/81|0)];opp[i]=plus[N*i+i];rep[i]=Math.min(i,opp[i]);}
const buf=raw('rows.bin','1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'),tables=new Map();
for(let p=0;p<buf.length;p+=55){const m=buf[p],i=buf.readUInt16LE(p+1),cells=[];for(let k=0;k<13;k++)cells.push(N*buf.readUInt16LE(p+3+4*k)+buf.readUInt16LE(p+5+4*k));tables.set(8192*m+i,cells);}
const roster=new Uint8Array(36*1024);
for(const line of fs.readFileSync(path.join(data,'authorized.tsv'),'utf8').trimEnd().split('\n')){const [m,i]=line.trim().split(/\s+/).map(Number),k=8192*m+i;roster[k>>3]|=1<<(k&7);}
if(hash(roster)!=='f22d3c5c3fe7215552c637a60a843391e68ece893dd71835346b8339ac349fa1')throw Error('roster digest');
const D=new Int16Array(N).fill(-1);
for(const line of raw('bare.txt','797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635').toString().trim().split('\n')){const [d,t]=line.split(' ').map(Number);D[d]=D[opp[d]]=t;}
for(const k of tables.get(7*8192+1352)){const d=k/N|0;D[d]=D[opp[d]]=k%N;}
const positive=Array.from({length:F},()=>[]);for(let i=0;i<L;i++)if(flags[i]===1)positive[i/N|0].push(i%N);
const g={N,F,L,lab,ring,flags,plus,opp,rep,tables,roster,D,positive};
const json=o=>JSON.stringify(o)+'\n';
function writeNew(file,bytes){if(fs.existsSync(file)){if(!Buffer.from(bytes).equals(fs.readFileSync(file)))throw Error('different proof at '+file);return;}const tmp=file+'.'+process.pid+'.tmp';fs.writeFileSync(tmp,bytes);fs.renameSync(tmp,file);}
for(const id of ids){
 const home=path.join(dest,String(id));fs.mkdirSync(home,{recursive:true});
 const complete=path.join(home,'complete.json');if(fs.existsSync(complete))continue;
 const original=fs.readFileSync(path.join(data,'projected','m19-'+id+'.json')),originalSha=hash(original),first=JSON.parse(original),proofs=[];
 function visit(prefix){if(prefix.length>=35)throw Error('full native selection needs a separate geometric test');const file=path.join(home,prefix.map(x=>x.join('-')).join('_')+'.json');let doc;
   if(fs.existsSync(file)){doc=JSON.parse(fs.readFileSync(file,'utf8'));}else{const z=checkRequiredMark(g,prefix,negative);doc=z.contradiction?z:z.proofs[0];}
   if(JSON.stringify(doc.prefix)!==JSON.stringify(prefix))throw Error('wrong physical prefix');const checked=verifyNativeCoordinateNode(g,negative,doc);writeNew(file,json(doc));proofs.push(doc);
   if(prefix.length===1 && (doc.required!==first.required||JSON.stringify(doc.remaining)!==JSON.stringify(first.remaining)))throw Error('original C++ partition mismatch');
   if(!doc.contradiction)for(const ch of doc.remaining)visit([...prefix,[doc.required,ch]]);
   return checked;
 }
 visit([[19,id]]);
 const tree={fixed:[7,1352],excluded:[19,id],original_native_domain:proofs[0],successor_certificates:proofs.slice(1)},verified=verifyNativeCoordinateTree(g,negative,tree),src=Buffer.from(json(tree));
 const row={id,initial_cpp_sha256:originalSha,raw_bytes:src.length,raw_sha256:hash(src),proof_zlib_base64:deflateSync(src).toString('base64'),coordinate_replay:verified};
 if(hash(flags)!=='c3933c886b5a531fe7137cf8297b48a8df62116bb9cd65d4decfd1118bb4c45d')throw Error('base physical flags changed while checking candidates');
 writeNew(complete,json({condition:[7,1352],roots:[id],decoder:'Base64 and zlib yield the JSON tree for verify-complete-native-root.py.',verified:[row]}));
 console.log(JSON.stringify({id,nodes:proofs.length,joins:verified.physical_joins,transfers:verified.class_transfers,proof_sha256:row.raw_sha256}));
}
