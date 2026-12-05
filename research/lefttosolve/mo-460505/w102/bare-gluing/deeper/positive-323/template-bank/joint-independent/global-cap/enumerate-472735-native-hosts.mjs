import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {inflateSync,deflateSync} from 'node:zlib';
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
function screenNextSnapshot(M,previous,decode,keysPrevious,startBitmap,nonOverlapMask,newOrbitReps,cases,rulesRaw,pack){
 const V=2187,raw=nonOverlapMask,delta=new Uint8Array(raw),full=new Uint8Array(startBitmap);
 let add=0,overlap=0;for(let i=0;i<raw.length;i++){if(raw[i]&full[i])throw Error('Incorrect baseline for new mask');full[i]|=raw[i];}
 for(const [a,t]of newOrbitReps)for(const d of [a,M.rep[M.plus(a,t)],M.rep[M.minus(a,t)]]){
  const k=d*V+t,flag=1<<(k%8);if(full[k>>3]&flag)overlap++;else add++;delta[k>>3]|=flag;full[k>>3]|=flag;
 }
 const key=(d,t)=>Math.min(d,M.rep[M.plus(d,t)],M.rep[M.minus(d,t)])*V+t,bit=(b,n)=>(b[n>>3]>>(n%8))&1;
 const edges=new Map;for(const q of cases)if(q.end===null)for(const [a,t]of q.newFacts){const u=key(q.d,q.t),v=key(a,t);if(!edges.has(u))edges.set(u,new Set);edges.get(u).add(v);}
 const atoms=new Map,rules=rulesRaw.map(c=>c.map(([d,t])=>key(d,t)));for(const c of rules)for(const f of c)if(!atoms.has(f))atoms.set(f,1n<<BigInt(atoms.size));
 const compiled=rules.map(c=>c.reduce((k,f)=>k|atoms.get(f),0n));
 const totals={},per=[],masks=[];for(let i=0;i<36;i++){
  let prev=previous[i],live0=decode(prev.bitmaps[keysPrevious.live]),direct0=decode(prev.bitmaps[keysPrevious.direct]),dormant=decode(prev.bitmaps[keysPrevious.dormant]);
  const collection=Object.fromEntries(['raw_direct','raw_added_mask','raw_clause_direct','raw_clause_after_implications','live_before_new_clauses','live_after_all','live_dormant','live_with_inferred_orbits'].map(k=>[k,new Uint8Array(Math.ceil(prev.domain/8))]));
  const counts={};for(const s of M.geometry[i].values())for(let j=0;j<4;j++){
   const index=4*s.z+j,u=j>>1?M.neg[s.a]:s.a,v=j&1?M.neg[s.v]:s.v;
   const native=[...s.one.map(d=>d*V+u),...s.two.map(d=>d*V+v),...s.ss.map(d=>d*V)];
   const accepted=!!bit(live0,index),direct=native.some(f=>bit(delta,f)),afterDirect=!!bit(direct0,index)||direct;
   const assigned=new Set([key(s.one[0],u),key(s.two[0],v),...s.ss.map(d=>d*V)]);let sig=0n;for(const d of assigned)sig|=atoms.get(d)||0n;
   const initialClause=!!sig&&compiled.some(c=>(c&sig)===c);let forcedConflict=false,Q=[...assigned].filter(f=>edges.has(f));
   for(let q=0;q<Q.length;q++)for(const t of edges.get(Q[q]))if(!assigned.has(t)){assigned.add(t);const d=Math.floor(t/V),a=t%V;
    if(M.base[d]===a)continue;sig|=atoms.get(t)||0n;if([d,M.rep[M.plus(d,a)],M.rep[M.minus(d,a)]].some(k=>bit(delta,k*V+a)))forcedConflict=true;
    if(edges.has(t))Q.push(t);}
   const clause=initialClause||(!!sig&&compiled.some(c=>(c&sig)===c));
   const survivorBefore=accepted&&!direct&&!forcedConflict,final=survivorBefore&&!clause,usable=final&&!!bit(dormant,index);
   const flags={original:true,prior_snapshot_live:accepted,raw_direct:afterDirect,raw_added_mask:direct,
    raw_clause_direct:initialClause,raw_clause_after_implications:clause,raw_new_inferred_cell_conflict:forcedConflict,
    live_before_new_clauses:survivorBefore,live_after_all:final,live_dormant:usable,live_with_inferred_orbits:final&&!usable,
    signed_delta_excluded_from_prior:accepted&&direct,inferred_cell_excluded_after_direct:accepted&&!direct&&forcedConflict,
    rule_excluded_after_new_mask:survivorBefore&&clause,rules_would_remove_from_prior:accepted&&clause,overlap_delta_and_clause_in_prior:accepted&&direct&&clause};
   for(const [k,val]of Object.entries(flags))if(val){counts[k]=(counts[k]||0)+1;totals[k]=(totals[k]||0)+1;if(collection[k])collection[k][index>>3]|=1<<(index%8);}
  }per.push({support:i,counts});masks.push({support:i,domain:prev.domain,bitmaps:Object.fromEntries(Object.entries(collection).map(([k,b])=>[k,pack(b)]))});
 }
 let n=0;for(let b of full)while(b){n++;b&=b-1;}
 return {report:{sample:323,negative_cells:n,new_clauses:rulesRaw.length,additional_pencil_cells_without_overlap:add,extra_pencil_cells_overlapping:overlap,totals,per_support:per,ambient_solution:false},masks,full};
}
export function previousBitmap(M,input,pos,inflate){
 const root=join(pos,'nonvector-plane-1','native-pair-census'),g=join(pos,'template-bank','joint-independent','global-cap'),short=join(pos,'short-domain');
 const out=Buffer.alloc(Math.ceil(2187**2/8)),merge=x=>{for(let i=0;i<out.length;i++)out[i]|=x[i];},put=(d,t)=>{let k=d*2187+t;out[k>>3]|=1<<(k%8);};
 const orbit=(d,t)=>{for(const a of [d,M.rep[M.plus(d,t)],M.rep[M.minus(d,t)]])put(a,t);};
 for(const m of input.masks)merge(inflate(m.bitmask_zlib_base64));for(const d of [750,778,806])put(d,28);
 const prev=read(join(g,'p1-pairs-versus-six-packings.json')),b=Buffer.from(prev.packed_orbit_representatives,'base64');
 for(let i=0;i<b.length;i+=3)orbit(16*b[i]+(b[i+1]>>4),(b[i+1]&15)*256+b[i+2]);
 orbit(901,709);merge(inflate(read(join(short,'post-p1-class-orbits.json')).bitmask_zlib_base64));
 const support=read(join(root,'native-intersections.json'));
 for(const [d,t]of support.unique_new_forbidden_orbits)orbit(d,t);
 for(const t of read(join(root,'pencil-41','census.json')).new_obstructions)orbit(41,t);
 merge(inflate(read(join(short,'post-p1-affine-orbits.json')).bitmask_zlib_base64));
 if(createHash('sha256').update(out).digest('hex')!=='2daf59bafd0e72a56f964f019ea6955986e2851dd962d56aa9b4571dbbbd45d2')throw Error('Wrong 397544 base');return out;
}

const [pos,out]=process.argv.slice(2);
if(!out)throw Error('Usage: node enumerate-472735-native-hosts.mjs POS OUTPUT');
const dir=join(pos,'template-bank','joint-independent','global-cap'),nat=join(pos,'nonvector-plane-1','native-pair-census'),pencil=join(nat,'pencil-41'),sh=join(pos,'short-domain');
const input=readInputs(pos),inflate=s=>inflateSync(Buffer.from(s,'base64')),M=buildModel(input,inflate),hash=b=>createHash('sha256').update(b).digest('hex');
const start=previousBitmap(M,input,pos,inflate),general=inflate(read(join(sh,'general-pair-forbidden-sums.json')).bitmask_zlib_base64);
for(let k=0;k<start.length;k++)start[k]|=general[k];
const supplemental=[...read(join(pencil,'fragment-intersections.json')).new_excluded,...read(join(pencil,'four-vector-planes.json')).added_excluded_values,read(join(pencil,'rank-seven-1775.json')).conditional_signed_sum[1]];
for(const t of supplemental)for(const d of [41,M.rep[M.plus(41,t)],M.rep[M.minus(41,t)]]){const k=d*2187+t;start[k>>3]|=1<<(k%8);}
if(hash(start)!=='4175352d65ff12fbcff83540ee40b2b02b0832cbd8a4273046a71cd53525d7f8')throw Error('Incorrect preceding 439,344-cell matrix');

function addFamily(mask,d,t){for(const a of [d,M.rep[M.plus(d,t)],M.rep[M.minus(d,t)]]){const k=a*2187+t;mask[k>>3]|=1<<(k%8);}}
const second=inflate(read(join(sh,'general-pairs-second-forbidden-sums.json')).bitmask_zlib_base64);for(let j=0;j<start.length;j++)start[j]|=second[j];
for(const t of [409,670,791,1695,1711,1935])addFamily(start,41,t);
if(hash(start)!=='6c0b7f64c4996cdefea2692021364089b0249015ac7cb0acd9acc318a7964bba')throw Error('Incorrect preceding 470,683-cell matrix');
const third=inflate(read(join(sh,'general-pairs-third-forbidden-sums.json')).bitmask_zlib_base64),vectors=inflate(read(join(sh,'vector-1297-forbidden-sums.json')).bitmask_zlib_base64);
for(let j=0;j<third.length;j++){if(third[j]&vectors[j])throw Error('Non-disjoint increments');third[j]|=vectors[j];}
const six=[[116,445],[140,446],[161,662],[482,1745],[912,645],[949,646]];
// The six families were physically replayed in 752bd9b2d63a3bc3f500b841232f6c9d5ccde003.
const encode=b=>deflateSync(b,{level:9}).toString('base64'),result=screenNextSnapshot(M,read(join(dir,'native-470683-masks.json')).per_support,inflate,{live:'live_after_all',direct:'raw_direct',dormant:'live_dormant'},start,third,six,read(join(nat,'native-intersections.json')).certificates,[],encode);
result.report.signed_mask_sha256=hash(result.full);if(result.report.signed_mask_sha256!=='233fef2dcfd2c63c433b2076ea4918046c60863fe714756c42f0507f85f89b51')throw Error('Wrong 472,735 matrix');
mkdirSync(out,{recursive:true});const countText=JSON.stringify(result.report)+'\n';writeFileSync(join(out,'native-472735-counts.json'),countText);
writeFileSync(join(out,'native-472735-masks.json'),JSON.stringify({sample:323,encoding:'zlib then base64, LSB-first, local ID one is bit zero',counts_sha256:hash(countText),per_support:result.masks})+'\n');
function nativeUnion(M,rows,decode){
 const V=2187,data=new Uint8Array(Math.ceil(V*V/8)),per=[],all=new Set;let n=0,shorts=0,visits=0;
 for(const [i,geos]of M.geometry.entries()){
  const bit=decode(rows[i].bitmaps.live_after_all),own=new Set,base=M.native[i];
  for(const s of geos.values())for(let k=0;k<4;k++){
   const z=s.z*4+k;if(!(bit[z>>3]&(1<<(z%8))))continue;const u=k>>1?M.neg[s.a]:s.a,t=k&1?M.neg[s.v]:s.v;
   const facts=[...base.arms.map(r=>[r,base.s]),...s.one.map(r=>[r,u]),...s.two.map(r=>[r,t]),...s.ss.map(r=>[r,0])];
   if(facts.length!==13||new Set(facts.map(p=>p[0])).size!==13||facts.some(([r])=>r!==M.rep[r]||!s.H.includes(r)))throw Error('Not a complete vector plane');
   for(const [d,v]of facts){const key=d*V+v;data[key>>3]|=1<<(key%8);own.add(key);all.add(key);}visits+=13;n++;
  }
  per.push({native_support:i,distinct_cells:own.size,distinct_short_cells:[...own].filter(k=>!(k%V)).length});
 }
 for(const k of all)if(!(k%V))shorts++;
 return {bitmap:data,metadata:{scoped_root:323,signed_native_placements:n,cell_visits:visits,distinct_cells:all.size,distinct_short_cells:shorts,distinct_long_cells:all.size-shorts,per_support:per}};
}
const combined=nativeUnion(M,result.masks,inflate),receipt=combined.metadata;receipt.bitmask_sha256=hash(combined.bitmap);
if(receipt.bitmask_sha256!=='2a41a3efaa8fdbab8c9c1c14b73fdda775c1ef58a3068b1e677cc140ad9b6563')throw Error('Wrong placements union');
Object.assign(receipt,{encoding:'zlib then base64, k=2187*d+t, LSB-first, projective d=min(d,-d), 1=occurs in at least one surviving native assignment',signed_negative_cell_matrix_sha256:result.report.signed_mask_sha256,raw_bytes:combined.bitmap.length,bitmask_zlib_base64:encode(combined.bitmap)});
writeFileSync(join(out,'native-possible-472735.json'),JSON.stringify(receipt)+'\n');console.log(JSON.stringify({counts:result.report.totals,distinct_cells:receipt.distinct_cells,possible_sha256:receipt.bitmask_sha256}));
