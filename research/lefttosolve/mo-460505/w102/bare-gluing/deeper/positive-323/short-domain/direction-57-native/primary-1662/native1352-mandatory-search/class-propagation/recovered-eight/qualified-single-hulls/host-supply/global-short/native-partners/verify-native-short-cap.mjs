#!/usr/bin/env node
// Run on an immutable W102 checkout with the positive-323 directory as the first argument.
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
const specimen=resolve(process.argv[2] || '.');
const H="short-domain/direction-57-native/primary-1662/native1352-mandatory-search/class-propagation/recovered-eight/qualified-single-hulls/host-supply/", F="template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/", S=H+'global-short/';
const read=path=>JSON.parse(readFileSync(resolve(specimen,path),'utf8'));
if(!Uint8Array.fromBase64)Uint8Array.fromBase64=text=>Uint8Array.from(Buffer.from(text,'base64'));
function inflate(source, bytes){
 const result=Uint8Array.from(inflateSync(Buffer.from(source,'base64')));
 if(bytes!=null && result.byteLength!==bytes)throw Error('Unexpected inflated length');
 return result;
}
const sha256=raw=>createHash('sha256').update(raw).digest('hex');
const files={
 nativeTripData0:F+'native-59984-physical.json',
 nativeTripData1:S+'native-partners/physical-projection.json',
 nativeTripData2:S+'short-companions/complete.json',
 'tripHorn:left':H+'exact/single-space-implications.json',
 'tripHorn:right':S+'host-supply/single-space-implications.json',
 'tripHorn:extra':S+'translated-intersections.json',
 'tripHorn:wingS':F+'root-246581/wing-horn-4709.json',
 'tripHorn:wingL':F+'root-246581/wing-signed-successors-2376.json'
};
const memo=new Map();
function datum(key){
 if(!memo.has(key)){
  const path=key.startsWith('trip-shard:')?S+'short-companions/'+key.slice(11):files[key];
  if(!path)throw Error('Unknown data file '+key);
  memo.set(key,read(path));
 }
 return memo.get(key);
}
function prep(){
const N=2187,plus=new Uint16Array(N*N),inv=new Uint16Array(N),rep=new Uint16Array(N);for(let x=0;x<N;x++)for(let y=0;y<N;y++)plus[x*N+y]=(x%3+y%3)%3+3*plus[(x/3|0)*N+(y/3|0)];for(let x=0;x<N;x++){inv[x]=plus[x*N+x];rep[x]=Math.min(x,inv[x]);}const arms=(d,t)=>[d,rep[plus[d*N+t]],rep[plus[d*N+inv[t]]]],key=(d,t)=>N*Math.min(...arms(d,t))+t;const j=datum('nativeTripData0'),d=datum('nativeTripData1'),bits=inflate(d.native_zlib_base64),b=inflate(j.grouped_zlib_base64,j.grouped_bytes);if(sha256(bits)!==d.native_sha256||sha256(b)!==j.grouped_sha256)throw Error('rows checksum');const data=new DataView(b.buffer,b.byteOffset,b.byteLength);let p=0;const u8=()=>b[p++],u16=()=>{p+=2;return data.getUint16(p-2,true)},u32=()=>{p+=4;return data.getUint32(p-4,true)};const rows=Array.from({length:36},()=>[]),gd=new Map,add=(k,v)=>{if(!gd.has(k))gd.set(k,new Set);gd.get(k).add(v)};for(const tag of ['left','right']){let j=datum('tripHorn:'+tag);const w=inflate(j.implication_pairs_LE32_zlib_base64);if(sha256(w)!==j.implication_pairs_LE32_sha256)throw Error(tag);const dv=new DataView(w.buffer,w.byteOffset,w.byteLength);for(let i=0;i<w.length;i+=8)add(dv.getUint32(i,true),dv.getUint32(i+4,true));}
for(const [k,qs] of Object.entries(datum('tripHorn:extra').additional_implications_for_unexcluded_shorts))for(const v of qs)add(+k,v);for(const t of ['wingS','wingL']){const j=datum('tripHorn:'+t),w=Uint8Array.fromBase64(j[t==='wingS'?'raw_records_base64':'records_base64']);if(sha256(w)!==j.raw_sha256)throw Error(t);let v=new DataView(w.buffer),l=t==='wingS'?23:18;for(let i=0;i<w.length;i+=l){let k=v.getUint32(i,true);if(t==='wingL')add(k,v.getUint32(i+4,true));else for(let q=13;q<=19;q+=2)add(k,N*v.getUint16(i+q,true));}}
const fixed=new Set(datum('tripHorn:left').canonical_fixed);const knownShort=Array.from(fixed).filter(k=>k%N===0).map(k=>k/N);const allKeys=new Set;const demandHoles=new Map;for(let m=0;m<36;m++){if(m!==u8())throw Error('order');const ng=u16();for(let gi=0;gi<ng;gi++){let ax=Array.from({length:13},u16),nm=u16();for(let n=0;n<nm;n++){const id=u16(),codes=[u8(),u8(),u8()],cols=u32(),ix=m*8192+id;if(!(bits[ix>>3]>>(ix%8)&1))continue;
const sums=codes.map(c=>c&16?inv[ax[c&15]]:ax[c&15]);let table=new Map,own=new Set;for(let j=0;j<13;j++){let c=(cols>>>(2*j))&3,s=c?sums[c-1]:0;own.add(key(ax[j],s));table.set(ax[j],s);}if(own.size!==7)throw Error('incomplete table');const full=new Set(own);for(let k of full)for(let y of gd.get(k)||[])full.add(y);
const demand=new Map,us=[],ss=[];for(const k of full){if(fixed.has(k))continue;let t=k%N;us.push(k);allKeys.add(k);if(!t)ss.push(k/N);let as=arms(k/N|0,t);for(const a of as){if(demand.has(a)&&demand.get(a)!==t)throw Error('single case sums');demand.set(a,t);}if(t)demandHoles.set(k,rep[t]);}
const shortSet=new Set(ss);const withFixed=[...ss,...knownShort],third=new Set;for(let i=0;i<withFixed.length;i++)for(let j=i+1;j<withFixed.length;j++){let a=withFixed[i],bb=withFixed[j];third.add(rep[plus[a*N+bb]]);third.add(rep[plus[a*N+inv[bb]]]);}
rows[m].push({id,ix,ax,table,own,demand,us,ss,shortSet,third,full});}}}if(p!==b.length||rows.flat().length!==14621)throw Error('total');for(const r of rows)r.sort((a,b)=>a.id-b.id);
const companions=new Map;for(const [name,rawSha] of datum('nativeTripData2').witness_shards){const z=datum('trip-shard:'+name),w=inflate(z.payload_zlib_base64,z.uncompressed_bytes);if(sha256(w)!==z.uncompressed_sha256)throw Error(name);let i=0;function u(){let a=0,s=0;do{let c=w[i++];a+=(c&127)*2**s;if(c<128)return a;s+=7;}while(i<w.length);throw Error('uleb');}while(i<w.length){let s=u()/N,n=u(),k=0;const v=new Set;for(let j=0;j<n;j++){k+=u();u();if(allKeys.has(k))v.add(k);}companions.set(s,v);}}
const compatible=(a,b)=>{
 if(a.ax!==b.ax){let common=0,non=false;for(const x of a.ax)if(b.table.has(x)){common++;if(a.table.get(x)||b.table.get(x))non=true;}
 if(common===13){for(const x of a.ax)if(a.table.get(x)!==b.table.get(x))return false;}else if(common>1||non)return false;
 }else{for(const x of a.ax)if(a.table.get(x)!==b.table.get(x))return false;}
 for(const [x,v] of a.demand){let s=b.demand.get(x);if(s!==undefined&&s!==v)return false;}
 for(const [r,t] of [[a,b],[b,a]]){for(let x of r.ss){if(t.third.has(x))return false;let forbidden=companions.get(x);if(forbidden)for(let k of t.us)if(forbidden.has(k))return false;}
 for(const k of r.us){let h=demandHoles.get(k);if(h!==undefined&&t.table.get(h)&&!t.own.has(k))return false;}}
 return true;};return {N,plus,rep,inv,rows,compatible,sha256,companions,knownShort};
}

function verifyRecords(z,ledger,capacity,five,mask,companionProofs) {
 const {N,plus,inv,rep,rows,sha256}=z,known=new Set(z.knownShort),all=new Map(rows.flat().map(r=>[r.ix,r]));
 const fixed=ledger.canonical_fixed,K=new Set(fixed);
 for(const [mark,id] of capacity.native_ids)for(const q of all.get(mark*8192+id).full)K.add(q);
 const eq=(x,y)=>x.size===y.size&&[...x].every(k=>y.has(k));
 if(!eq(K,new Set(capacity.signs)))throw Error('signed closure');
 const shorts=new Set([...K].filter(k=>k%N===0).map(k=>k/N));
 if(!eq(shorts,new Set(capacity.shorts)))throw Error('shorts');
 const files=new Map(capacity.short_pair_witnesses.map(([s,k,file,number])=>[s+','+k,[file,number]])),matches=new Set();
 for(const [filename,data] of companionProofs){
  let cursor=0;
  const uint=()=>{let n=0,shift=1;while(cursor<data.length){const byte=data[cursor++];n+=(byte&127)*shift;if(byte<128)return n;shift*=128;}throw Error('truncated integer');};
  while(cursor<data.length){const root=uint(),count=uint();let key=0;for(let j=0;j<count;j++){
   key+=uint();const code=uint(),tag=root/N+','+key,seen=files.get(tag);
   if(seen&&seen[0]===filename){if(seen[1]!==code)throw Error('mismatched physical witness');matches.add(tag);}
  }}
 }
 if(matches.size!==files.size)throw Error('missing physical proof');
 const claimed=new Set();
 for(const [s,why] of capacity.proofs){
  if(s<=0||s>=N||s!==rep[s]||claimed.has(s)||shorts.has(s))throw Error('direction');
  claimed.add(s);const [type,a,b]=why;
  if(type==='signed_mask'){if(a!==s||!(mask[s*N>>3]>>((s*N)%8)&1))throw Error(type);}
  else if(type==='cap_line'){if(!shorts.has(a)||!shorts.has(b)||a===b||![rep[plus[a*N+b]],rep[plus[a*N+inv[b]]]].includes(s))throw Error(type);}
  else if(type==='short_pair'){if(!matches.has(a+','+b)||!(a===s&&K.has(b)||b===s*N&&shorts.has(a)))throw Error(type);}
  else if(type==='known_long'){
   const t=a%N,d=Math.floor(a/N);if(!t||!K.has(a)||![d,rep[plus[d*N+t]],rep[plus[d*N+inv[t]]]].includes(s))throw Error(type);
  }else throw Error(type);
 }
 const dirs=new Set(Array.from({length:N-1},(_,i)=>i+1).filter(i=>rep[i]===i));
 const remain=new Set([...dirs].filter(i=>!claimed.has(i)&&!shorts.has(i)));
 if(!eq(remain,new Set(capacity.options))||capacity.clique_cover.flat().length!==remain.size||!eq(remain,new Set(capacity.clique_cover.flat())))throw Error('clique partition');
 let cliqueEdges=0;
 for(const c of capacity.clique_cover)for(let i=0;i<c.length;i++)for(let j=0;j<i;j++){
  let x=c[i],y=c[j];if(!shorts.has(rep[plus[x*N+y]])&&!shorts.has(rep[plus[x*N+inv[y]]])&&!matches.has(x+','+y*N)&&!matches.has(y+','+x*N))throw Error('unchecked edge');
  cliqueEdges++;
 }
 const upper=shorts.size+capacity.clique_cover.length;if(upper!==capacity.upper||upper>=112)throw Error('capacity');
 const bytes=Uint8Array.fromBase64(five.choices_le16_base64);
 if(sha256(bytes)!==five.choices_le16_sha256)throw Error('support digest');
 let p=0,hosts=0,pairs=0,capPairs=0,maxCap=0;
 for(let m=0;m<36;m++){
  if(five.omitted_source_marks.includes(m))continue;
  for(const root of rows[m]){
   if(p+10>bytes.length)throw Error('missing support');
   const chosen=new Map([[m,root]]);
   for(const n of five.anchors){
    const id=bytes[p]+256*bytes[p+1];p+=2;const r=all.get(n*8192+id);
    if(!r||n===m&&id!==root.id)throw Error('invalid native choice');chosen.set(n,r);
   }
   const rs=[...chosen.values()],S=new Set(known);
   for(const r of rs)for(const s of r.ss)S.add(s);
   for(let i=0;i<rs.length;i++)for(let j=0;j<i;j++){
    if(!z.compatible(rs[i],rs[j]))throw Error('incompatible tables');pairs++;
   }
   for(const x of S)for(const y of S)if(x<y){
    if(S.has(rep[plus[x*N+y]])||S.has(rep[plus[x*N+inv[y]]]))throw Error('three collinear shorts');capPairs++;
   }
   maxCap=Math.max(maxCap,S.size);hosts++;
  }
 }
 if(hosts!==five.qualifying_roots||p!==bytes.length||pairs!==five.replayed_pair_incidences||capPairs!==five.replayed_distinct_short_pairs)throw Error('support count');
 return {tested_native_rows:hosts,paired_plane_checks:pairs,projective_short_pair_checks:capPairs,maximum_checked_shorts:maxCap,seven_table_cap_bound:upper,required_shorts:shorts.size,individual_options:remain.size,cliques:capacity.clique_cover.length,clique_edges:cliqueEdges,original_companion_witnesses:matches.size};
}
const geometry=prep();
const traces=datum('nativeTripData2').witness_shards.map(([name])=>{
 const j=datum('trip-shard:'+name);
 return [name,inflate(j.payload_zlib_base64,j.uncompressed_bytes)];
});
const answer=verifyRecords(geometry,datum('tripHorn:left'),read(S+'native-partners/seven-native-cap-97.json'),
 read(S+'native-partners/five-anchor-supports.json'),inflate(datum('nativeTripData1').bitmask_zlib_base64),traces);
console.log(JSON.stringify(answer));
