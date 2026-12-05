import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {buildModel} from './cap-repair-latest.mjs';
const read=p=>JSON.parse(readFileSync(p,'utf8'));
function readInputs(pos){
  const bank=join(pos,'template-bank'),dir=join(bank,'joint-independent','global-cap'),short=join(pos,'short-domain');
  return {root:read(join(pos,'nonvector-plane-1','translated-line-search','input.json')),
    cross:read(join(bank,'joint-independent','verified-native-overlap.json')),
    masks:['nonvector','bose','pencil','symmetric','implication','conditional'].map(n=>read(join(short,n+'-forbidden-sums.json'))).concat(read(join(short,'signed-singleton-union.json'))),
    clauseRows:[...read(join(bank,'forbidden-conjunctions.json')).clauses,...read(join(bank,'minimized-deeper-bank.json')).forbidden_conjunctions,
      ...read(join(bank,'case-1392-sparse.json')).forbidden_conjunctions,...read(join(dir,'strong-four-host-clauses.json')).clauses,
      read(join(dir,'four-portable-clause.json')),...read(join(dir,'conditioned-root-66-closure.json')).wide_replay.clauses]};
}
function probeSuite(M,packed,candidates){
 const alphabet='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/',bytes=[];
 let bits=0,held=0;for(const c of packed){const k=alphabet.indexOf(c);if(k<0)throw Error('Bad encoding');bits=(bits<<6)|k;held+=6;if(held>=8){held-=8;bytes.push((bits>>held)&255);}}
 if(bytes.length!==888)throw Error('Wrong byte count');const forbidden=new Map;
 for(let i=0;i<bytes.length;i+=3){let d=16*bytes[i]+(bytes[i+1]>>4),t=(bytes[i+1]&15)*256+bytes[i+2];
  if(d!==M.rep[d]||!d||!t||t>=2187)throw Error('Invalid signed orbit');
  for(const a of [d,M.rep[M.plus(d,t)],M.rep[M.minus(d,t)]]){const k=a*2187+t;if(forbidden.has(k))throw Error('Overlapping signed orbit');forbidden.set(k,[d,t]);}}
 const rows={};
 for(const [name,hosts]of Object.entries(candidates)){
  const hit=new Map;
  for(const h of hosts){const s=M.geometry[h.orbit].get(h.v*2187+h.a);
   const u=h.sign_a?M.neg[h.a]:h.a,v=h.sign_v?M.neg[h.v]:h.v;
   for(const [r,t]of [...s.one.map(r=>[r,u]),...s.two.map(r=>[r,v]),...s.ss.map(r=>[r,0])]){
    const k=r*2187+t;if(!forbidden.has(k))continue;hit.set(k,{cell:[r,t],proved_orbit:forbidden.get(k),host_orbit:h.orbit,signed_id:h.signed_id});}}
  for(const d of M.pg)if(M.base[d]>=0&&forbidden.has(d*2187+M.base[d]))throw Error('Bare contradiction from suite');
  rows[name]={host_count:hosts.length,hit_count:hit.size,hits:[...hit.values()]};
 }return {orbit_count:296,cell_count:forbidden.size,rows};
}
const [pos,file]=process.argv.slice(2);const j=read(file),data=readInputs(pos),inflate=s=>inflateSync(Buffer.from(s,'base64')),M=buildModel(data,inflate);
const cases={};for(const [name,ids]of Object.entries(j.canonical_signed_ids)){cases[name]=ids.map((id,i)=>{
 const z=Math.floor((id-1)/4),a=[...M.geometry[i].values()].find(s=>s.z===z);
 if(!a)throw Error('Invalid signed identifier');return {v:a.v,a:a.a,orbit:i,sign_a:((id-1)%4)>>1,sign_v:(id-1)%2,signed_id:id};});}
const r=probeSuite(M,j.packed_orbit_representatives,cases);
if(JSON.stringify(r)!==JSON.stringify(j.comparison))throw Error('Different comparison');
const m=Buffer.alloc(Math.ceil(2187**2/8));for(const mask of data.masks){const b=inflate(mask.bitmask_zlib_base64);for(let i=0;i<b.length;i++)m[i]|=b[i];}
for(const d of [750,778,806]){const k=d*2187+28;m[k>>3]|=1<<(k%8);}
const b=Buffer.from(j.packed_orbit_representatives,'base64');
for(let i=0;i<b.length;i+=3){const d=b[i]*16+(b[i+1]>>4),t=(b[i+1]&15)*256+b[i+2];for(const a of [d,M.rep[M.plus(d,t)],M.rep[M.minus(d,t)]]){
 const k=a*2187+t;if(m[k>>3]&(1<<(k%8)))throw Error('New suite repeats an old cell');m[k>>3]|=1<<(k%8);}}
if(createHash('sha256').update(m).digest('hex')!==j.combined_mask_sha256)throw Error('Combined mask mismatch');
console.log(JSON.stringify(r));

function inspectFamilies(M,candidates,cells){
 const screen=new Set(cells.map(([d,t])=>2187*d+t)),result={};
 for(const [name,hosts]of Object.entries(candidates)){
  const groups=[];let n=0;
  for(const h of hosts){let geom=M.geometry[h.orbit].get(h.v*2187+h.a),u=h.sign_a?M.neg[h.a]:h.a,v=h.sign_v?M.neg[h.v]:h.v;
   let tests=[...geom.one.map(r=>[r,u]),...geom.two.map(r=>[r,v]),...geom.ss.map(r=>[r,0])];
   let hits=tests.filter(([r,t])=>screen.has(2187*r+t));
   if(hits.length){groups.push({native_support:h.orbit,signed_host_id:h.signed_id,hits});n+=hits.length;}}
  const bare=M.pg.filter(r=>M.base[r]>=0&&screen.has(2187*r+M.base[r])).map(r=>[r,M.base[r]]);
  result[name]={hits:n+bare.length,affected_hosts:groups,bare_hits:bare};
 }return result;
}
const later=read(process.argv[4]),latest=read(join(pos,'short-domain','post-p1-class-orbits.json'));
const bitmap=inflate(latest.bitmask_zlib_base64);
if(createHash('sha256').update(bitmap).digest('hex')!==latest.bitmask_sha256)throw Error('Incorrect post-P1 class mask');
const added=[];for(let i=0;i<2187*2187;i++)if(bitmap[i>>3]&(1<<(i%8)))added.push([Math.floor(i/2187),i%2187]);
if(added.length!==1020)throw Error('Incorrect 340-orbit expansion');
const d901=[901,1011,1367].map(d=>[d,709]);
const native=later.new_native_intersections.flatMap(([d,t])=>[d,M.rep[M.plus(d,t)],M.rep[M.minus(d,t)]].map(a=>[a,t]));
for(const [d,t]of [...added,...d901,...native]){const k=d*2187+t;if(m[k>>3]&(1<<(k%8)))throw Error('Overlapping additional exclusion');m[k>>3]|=1<<(k%8);}
const proof={new21:inspectFamilies(M,cases,native),old340and901:inspectFamilies(M,cases,[...added,...d901]),
 hash:createHash('sha256').update(m).digest('hex')};
if(JSON.stringify(proof)!==JSON.stringify(later.comparison))throw Error('New crosswalk differs');
console.log(JSON.stringify(proof));
