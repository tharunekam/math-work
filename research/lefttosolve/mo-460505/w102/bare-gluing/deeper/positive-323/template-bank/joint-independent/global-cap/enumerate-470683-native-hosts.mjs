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
if(!out)throw Error('Usage: node enumerate-470683-native-hosts.mjs POS OUTPUT');
const dir=join(pos,'template-bank','joint-independent','global-cap'),nat=join(pos,'nonvector-plane-1','native-pair-census'),pencil=join(nat,'pencil-41'),sh=join(pos,'short-domain');
const input=readInputs(pos),inflate=s=>inflateSync(Buffer.from(s,'base64')),M=buildModel(input,inflate),hash=b=>createHash('sha256').update(b).digest('hex');
const start=previousBitmap(M,input,pos,inflate),general=inflate(read(join(sh,'general-pair-forbidden-sums.json')).bitmask_zlib_base64);
for(let k=0;k<start.length;k++)start[k]|=general[k];
const supplemental=[...read(join(pencil,'fragment-intersections.json')).new_excluded,...read(join(pencil,'four-vector-planes.json')).added_excluded_values,read(join(pencil,'rank-seven-1775.json')).conditional_signed_sum[1]];
for(const t of supplemental)for(const d of [41,M.rep[M.plus(41,t)],M.rep[M.minus(41,t)]]){const k=d*2187+t;start[k>>3]|=1<<(k%8);}
if(hash(start)!=='4175352d65ff12fbcff83540ee40b2b02b0832cbd8a4273046a71cd53525d7f8')throw Error('Incorrect preceding 439,344-cell matrix');
const clauses=[...read(join(dir,'native-pencil-58.json')).clauses.map(x=>x.required_extra_projective_defects),[[152,892],[275,0]]];
// Six axis-41 values are independently replayed at 66ec714467f4599edf2ba804ef05fd3f558d931b.
const supplemental2=[409,670,791,1695,1711,1935].map(t=>[41,t]);
const result=screenNextSnapshot(M,read(join(dir,'native-439344-masks.json')).per_support,inflate,{live:'final439344',direct:'raw439344_direct',dormant:'usable_without_inferred_orbits'},start,inflate(read(join(sh,'general-pairs-second-forbidden-sums.json')).bitmask_zlib_base64),supplemental2,read(join(nat,'native-intersections.json')).certificates,clauses,b=>deflateSync(b,{level:9}).toString('base64'));
result.report.signed_mask_sha256=hash(result.full);
if(result.report.signed_mask_sha256!=='6c0b7f64c4996cdefea2692021364089b0249015ac7cb0acd9acc318a7964bba')throw Error('Incorrect 470,683-cell matrix');
mkdirSync(out,{recursive:true});const countText=JSON.stringify(result.report)+'\n';writeFileSync(join(out,'native-470683-counts.json'),countText);
writeFileSync(join(out,'native-470683-masks.json'),JSON.stringify({sample:323,encoding:'zlib then base64, LSB-first, local ID one is bit zero',counts_sha256:hash(countText),per_support:result.masks})+'\n');
console.log(JSON.stringify(result.report.totals));
