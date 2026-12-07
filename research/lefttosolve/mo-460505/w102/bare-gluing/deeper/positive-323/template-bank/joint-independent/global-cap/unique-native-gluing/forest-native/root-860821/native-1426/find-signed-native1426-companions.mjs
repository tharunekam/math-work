import {execFileSync} from 'node:child_process';
import {strict as assert} from 'node:assert';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {writeFileSync} from 'node:fs';
const sources={"bank":["29404cd6ed5e1e34980068ddb9c6af26f12ac82e","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json"],"rootmask":["dc1a031e07af9e86910d335c42684c9e24fca916","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/native1426-full-signed-mask.json"],"bare":["17351369f123a1fc65d355cdb2798e9b396d1c50","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/absolute-signed-665409.json"],"lost":["b6bae770e2f3a073c56a769e141d13af4f28c081","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/native19-first-90-last-carriers.json"],"right":["a522992e54b880cbaffc7fbf10cd10da59ab8d46","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-861356/native-2971-support5/full-signed-d393-1553757.json"],"dual":["2b605e79a99d9b89da8eb35afcc0b8a8d85c92f6","research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426/d1297-57-two-donor-10310.json"]};
const evidence={"old":{"path":"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/canonical-73237.json","commit":"4cd385ab4247ccf84e1a5aa31b4d7907821d7d59","bytes":459485,"sha256":"8d4e3cb424c212ecd2376f6be8c1a5e7732b0bb5e8b2886d850d593d787f3d20"},"triangles":{"path":"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/bare-2784-signed-clauses.json","commit":"df114bf1ccd33c2764342ccd074f0e14779d742e","bytes":598463,"sha256":"61516a07a849c76a724a380c1979d5430ba4e17b83abed574f1b2342b2e35b56"},"p0":{"path":"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-9735/canonical-320158.json","commit":"2c8f2dee745a27fab480b96e4d31feda08aebe50","bytes":932921,"sha256":"14125a771c558d64fbb931460cf0548dda1b0fecc2282c6d60d9255ebf1b08d2"},"p1":{"path":"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-2784/canonical-209851.json","commit":"6573927babf9ffe44952fb47853dd39b58935283","bytes":865159,"sha256":"bea6ea89325dac760806056f523acb18f0d3e8d711013115ed67bbc7602f3404"},"edges":{"path":"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/complete-census-636579.json","commit":"f53932c2d53f719fe488c0f0858f55c1ce59e0f7","bytes":40213,"sha256":"27a75fa2d4bed4234e6f1bcd3c26681fddc6757fa9a358c6a7303042850df2f8"},"p2":{"path":"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/canonical-97726.json","commit":"382ba4261252028ec3734abd5cea05ceec0b057a","bytes":403429,"sha256":"d12762a57c8006ac4919a683d104226bb62f52ed98e9d3c27e49d63171bf85b4"},"p3":{"path":"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-137/signed-pairs-2233.json","commit":"5a830116921e9dda33256b3596132467b92d0e84","bytes":92341,"sha256":"adab151e2f8e766748ee8016a8aa786214feff9e29ae6eddbbd60444a0b612e1"},"wing":{"path":"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-246581/wing-horn-4709.json","commit":"ff97fd79d65c41a0f71c4197101239feec7bc91b","bytes":152491,"sha256":"5fd4500703f9ff32e24a9e51190430c137f42aa5e808182fc1f081c0812479f7"},"signed":{"path":"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-246581/wing-signed-successors-2376.json","commit":"9e9d92c12282b3d71d5a3ef7aa16d65bba9b46c0","bytes":58022,"sha256":"9cb830e6deb1e76fa1ad3907aa189b1175f80d8ba3a211cbe13ab036d2fc41a8"}};
function file(commit,path){return execFileSync('git',['show',commit+':'+path],{maxBuffer:24*1024*1024});}
const hash = u=>createHash('sha256').update(u).digest('hex');
const inflate=(s,n)=>{const b=inflateSync(Buffer.from(s,'base64'));assert.equal(b.length,n);return new Uint8Array(b);};
const files=Object.fromEntries(Object.entries(sources).map(([k,[pin,p]])=>[k,JSON.parse(file(pin,p))]));
const docs=Object.fromEntries(Object.entries(evidence).map(([name,info])=>{const raw=file(info.commit,info.path);assert.equal(hash(raw),info.sha256);return [name,JSON.parse(raw)];}));
function assemble(records,inflate,sha){
 const N=2187,L=3481*N,pack=records.roster,b=inflate(pack.grouped_zlib_base64,pack.grouped_bytes),view=new DataView(b.buffer,b.byteOffset,b.byteLength),negative=new Uint16Array(N);
 for(let i=1;i<N;i++)negative[i]=(3-i%3)%3+3*negative[Math.floor(i/3)];let i=0;const byte=()=>b[i++],word=()=>{let n=view.getUint16(i,true);i+=2;return n;},long=()=>{let n=view.getUint32(i,true);i+=4;return n;},groups=[];
 for(let s=0;s<36;s++){if(byte()!==s)throw Error('support mismatch');const gs=word(),g=[];for(let h=0;h<gs;h++){let axes=Array.from({length:13},word),rows=word();for(let r=0;r<rows;r++){let id=word(),totals=[0,...Array.from({length:3},()=>{let tag=byte(),a=axes[tag&15];return tag&16?negative[a]:a;})],codes=long(),signs=axes.map((d,k)=>[d,totals[(codes>>>(2*k))&3]]);let cells=totals.slice(1).map(t=>N*Math.min(...signs.filter(x=>x[1]===t).map(x=>x[0]))+t).concat(signs.filter(x=>!x[1]).map(x=>N*x[0]));g.push({s,id,signs,cells});}}groups.push(g);}if(i!==b.length)throw Error('native file length');
return groups; }
function coordinateTables(){
 const N=2187,add=new Uint16Array(N*N),neg=new Uint16Array(N);for(let x=0;x<N;x++){neg[x]=(3-x%3)%3+3*neg[Math.floor(x/3)];for(let y=0;y<N;y++)add[x*N+y]=(x+y)%3+3*add[Math.floor(x/3)*N+Math.floor(y/3)];}
 const plus=(x,y)=>add[x*N+y],minus=(x,y)=>plus(x,neg[y]),projective=x=>Math.min(x,neg[x]),key=(x,y,z)=>N*Math.min(projective(minus(x,y)),projective(minus(y,z)),projective(minus(z,x)))+plus(x,plus(y,z));
 return {add,neg,plus,minus,projective,key};
}

function markedSignedSolver(archive,docs,denied,inflate){
 const groups=assemble({roster:archive},inflate),ctx=coordinateTables(),N=2187,limit=1<<23,enc=(a,b)=>Math.min(a,b)*limit+Math.max(a,b),pairs=new Map,others=new Map,edges=new Map;
 const candidates=new Set;const salts=['old','later','triangles','p0','p1','p2','p3'];const unsigned=new Map;
 function* items(tag,src){
 if(tag==='p3'){for(let p of src.records)yield p.slice(0,2);return;}
 if(tag==='later'){yield* src.literal_sets;return;}
 const raw=base64bytes(src.packed_base64||src.leb128_base64);let off=0;const read=()=>{let n=0,m=1;for(;;){if(off>=raw.length)throw Error('truncated '+tag);const c=raw[off++];n+=(c&127)*m;if(c<128)return n;m*=128;}},seq=()=>Array.from({length:read()},read); 
 if(tag==='old'){let sum=0,dict=Array.from({length:read()},()=>sum+=read()),prev=[];for(let i=0;i<src.clauses;i++){const n=read(),c=read(),v=prev.slice(0,n);for(let j=0;j<c;j++)v.push((v.at(-1)||0)+read());yield v.map(x=>dict[x]);prev=v;}}
 else if(tag==='triangles'){const count=read();for(let i=0;i<count;i++){yield seq();read();let a=read();for(let j=0;j<2*a;j++)read();read();read();seq();seq();let z=read();for(let j=0;j<5*z;j++)read();}}
 else if(tag==='p0'){let a=0;while(off<raw.length){a+=read();let b=0,n=read();for(let k=0;k<n;k++){b+=read();yield[a,b];}}}
 else{let a=0,b=0;while(off<raw.length){let dx=read();a+=dx;b=(dx?0:b)+read();yield[a,b];}}
 if(off!==raw.length)throw Error('trailing bytes '+tag);
 }
 let counts={}; for(let [s,tag]of salts.entries()){let i=0;for(let arr of items(tag,tag==='later'?docs.old.separate_later_clauses:docs[tag])){const pos=i++*8+s;for(let k of arr)candidates.add(k);
 if(arr.length===2){let k=enc(...arr);if(!pairs.has(k))pairs.set(k,pos);}
 else if(arr.length===1)unsigned.set(arr[0],pos);
 else{const k=arr[0];if(!others.has(k))others.set(k,[]);others.get(k).push([arr,pos]);}}counts[tag]=i;}
 const addEdge=(a,b,source,i)=>{if(!edges.has(a))edges.set(a,[]);edges.get(a).push([b,source,i]);},canon=(d,t)=>N*Math.min(ctx.projective(d),ctx.projective(ctx.plus(d,t)),ctx.projective(ctx.minus(d,t)))+t,rec=k=>canon(Math.floor(k/N),k%N);
 docs.edges.edges.forEach(([a,targets],n)=>{for(let b of targets)addEdge(rec(a),rec(b),'physical_edges',n);});
 const w=base64bytes(docs.wing.raw_records_base64),hw=new DataView(w.buffer,w.byteOffset,w.byteLength);
 for(let j=0;j<w.length;j+=23)for(let c=0;c<4;c++)addEdge(hw.getUint32(j,true),N*hw.getUint16(j+13+2*c,true),'four_shorts',j/23);
 const sg=base64bytes(docs.signed.records_base64),hs=new DataView(sg.buffer,sg.byteOffset,sg.byteLength);
 for(let j=0;j<sg.length;j+=18)addEdge(hs.getUint32(j,true),hs.getUint32(j+4,true),'signed_successors',j/18);
 let fixed=new Set([N]);for(let g of groups){let arr=g[0].cells.filter(k=>k%N&&g.every(row=>row.cells.includes(k)));if(arr.length!==1)throw Error('original support');fixed.add(arr[0]);}if(fixed.size!==37)throw Error('bare law count');for(let k of groups[7].find(r=>r.id===1426).cells)fixed.add(k);
 const byId=groups.map(g=>new Map(g.map(r=>[r.id,r.cells])));const physicalArms=new Map;
 function arms(k){if(physicalArms.has(k))return physicalArms.get(k);let t=k%N,d=Math.floor(k/N),v=t?[d,ctx.projective(ctx.plus(d,t)),ctx.projective(ctx.minus(d,t))]:[d];physicalArms.set(k,v);return v;}
 function test(selected,extra=[]){
 const initial=new Set(fixed);for(const [m,id]of selected){const x=byId[m].get(id);if(!x)throw Error('unknown row');for(let k of x)initial.add(k);}
 for(const k of extra)initial.add(k);const known=new Set(initial),from=new Map,queue=[...initial];function stop(reason,needed){const trace=[],done=new Set;function prove(k){if(initial.has(k)||done.has(k))return;let e=from.get(k);if(!e)throw Error('unproved sign');prove(e[0]);trace.push(e);done.add(k);}for(let k of needed)prove(k);return {reason,edges:trace};}
 for(let j=0;j<queue.length;j++){const a=queue[j];for(const [b,src,i]of edges.get(a)||[]){if(!known.has(b)){known.add(b);from.set(b,[a,b,src,i]);queue.push(b);}}}
 const used=new Map,short=[],ss=new Set;
 for(let k of known){if(denied[k>>>3]&(1<<(k%8)))return stop(['fixed 1426 signed negative',k],[k]);
 const t=k%N;for(let a of arms(k)){const old=used.get(a);if(old!==undefined&&old%N!==t)return stop(['conflicting signed axis',a,old,k],[old,k]);used.set(a,k);}
 if(t===0){const d=Math.floor(k/N);for(let a of short){for(let b of [ctx.projective(ctx.plus(a,d)),ctx.projective(ctx.minus(a,d))])if(ss.has(b))return stop(['short cap',a,b,d],[N*a,N*b,N*d]);}short.push(d);ss.add(d);}}
 const atClause=(pos,cs)=>stop(['clause',salts[pos%8],Math.floor(pos/8),cs],cs);for(let i=0;i<queue.length;i++){const a=queue[i];if(unsigned.has(a))return atClause(unsigned.get(a),[a]);for(let j=0;j<i;j++){let b=queue[j],pos=pairs.get(enc(a,b));if(pos!==undefined)return atClause(pos,[Math.min(a,b),Math.max(a,b)]);}for(const [othersList,pos]of others.get(a)||[]){if(othersList.every(x=>known.has(x)))return atClause(pos,othersList);}}
 return null;
 }
 for(let k of edges.keys())candidates.add(k);
 for(let d=1;d<N;d++)if(ctx.projective(d)===d)candidates.add(N*d);
 const table=new Map([[1,0]]);for(let g of groups){let k=g[0].cells.find(k=>k%N&&g.every(r=>r.cells.includes(k))),t=k%N;for(let [a,u]of g[0].signs)if(t===u)table.set(a,t);}if(table.size!==109)throw Error('original marked axes');for(let q of groups[7].find(r=>r.id===1426).signs)table.set(...q);
 function viable(k){const t=k%N,d=Math.floor(k/N);if(!d||ctx.projective(d)!==d||canon(d,t)!==k||denied[k>>>3]&(1<<(k%8)))return false;if(t&&(ctx.projective(t)===d||table.get(ctx.projective(t))===0))return false;for(let a of arms(k)){const u=table.get(a);if(u!==undefined&&u!==t)return false;}return !fixed.has(k);}
 return {counts,test,candidates:[...candidates].filter(viable).sort((a,b)=>a-b),arms,spans:ctx};
}
function base64bytes(s){return new Uint8Array(Buffer.from(s,'base64'));}
const geo=coordinateTables(),bare=inflate(files.bare.bitmask_zlib_base64,597872),root=inflate(files.rootmask.bitmask_zlib_base64,597872),left=root.map((a,i)=>a|bare[i]),right=inflate(files.right.bitmask_zlib_base64,597872),dual=inflate(files.dual.bitmask_zlib_base64,597872);
const has=(mask,k)=>!!(mask[k>>>3]&(1<<(k&7)));
function insert(mask,k){const t=k%2187,d=Math.floor(k/2187),axes=new Set([d,geo.projective(geo.plus(d,t)),geo.projective(geo.minus(d,t))]);for(const a of axes){const u=2187*a+t;mask[u>>>3]|=1<<(u&7);}return axes.size;}
for(const x of files.lost.absences)insert(left,x.key);
for(const k of files.lost.strict_new_d57_keys)insert(dual,k);
insert(right,324*2187+58);
assert.equal(hash(dual),files.lost.new_d57_sha256);
assert.equal(hash(left),'54f31e3681091df6564f45a89adee95566c291990bd43f9cfb2eba0dfd2c82e9');
const solver=markedSignedSolver(files.bank,docs,left,inflate);
const proofs=[],shared=[],counts={};let extra=0;
for(const k of solver.candidates){const rule=solver.test([],[k]);if(!rule)continue;
 const axes=solver.arms(k),other=has(right,k);proofs.push({k,arms:axes,rule,matching_1352:other});
 counts[rule.reason[0]]=(counts[rule.reason[0]]||0)+1;
 if(other&&!has(dual,k)){extra+=insert(dual,k);shared.push(k);}}
const results={native7_original:1426,qualified_root:'D393=1330',premises:evidence,bare_input:sources.bare[0],qualified_input:sources.rootmask[0],prior_mark19_projection:sources.lost[0],input_qualified_sha256:hash(left),enumeration:'Every represented clause literal and positive antecedent plus every projective short direction. Normalization requires consistency with the 109 original signed axes and the fixed donor. This is a finite screening class.',candidate_count:solver.candidates.length,checked_signed_clause_counts:solver.counts,physical_proofs:proofs,terminal_counts:counts,alternative_1352:'2d69cadd53435f7837bc0b4b4f62e39658bd53fe',previous_general_d57:sources.lost[0],new_general_d57_keys:shared,new_d57_count:files.lost.new_d57_raw_count+extra,new_d57_sha256:hash(dual)};
if(!process.argv[2])throw Error('Usage: node find-signed-native1426-companions.mjs output.json');
writeFileSync(process.argv[2],JSON.stringify(results)+'\n');console.log(JSON.stringify([proofs.length,shared.length,results.new_d57_count,results.new_d57_sha256]));
