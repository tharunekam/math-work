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
function updateAllNative(M,input,oldSets,oldDecode,oldBitmap,general,axis41,certs,directClauses,inflate,encode){
 const V=2187,mask=oldBitmap.slice(),delta=inflate(general.bitmask_zlib_base64),pen=new Uint8Array(mask.length);
 if(mask.length!==delta.length)throw Error('Big mask size');
 for(let i=0;i<mask.length;i++){if(mask[i]&delta[i])throw Error('General mask overlaps base');mask[i]|=delta[i];}
 for(const t of axis41)for(const r of [41,M.rep[M.plus(41,t)],M.rep[M.minus(41,t)]]){const k=r*V+t;if(pen[k>>3]&(1<<(k%8)))throw Error('Repeated D41 family');pen[k>>3]|=1<<(k%8);mask[k>>3]|=1<<(k%8);}
 const test=(m,k)=>(m[k>>3]>>(k%8))&1, project=(d,t)=>Math.min(d,M.rep[M.plus(d,t)],M.rep[M.minus(d,t)])*V+t;
 const edges=new Map;for(const c of certs)if(c.end===null)for(const [d,t]of c.newFacts){
   const a=project(c.d,c.t),b=project(d,t);if(!edges.has(a))edges.set(a,new Set);edges.get(a).add(b);}
 const atom=new Map,rules=directClauses.map(c=>c.required_extra_projective_defects.map(([d,t])=>project(d,t)));
 for(const c of rules)for(const f of c)if(!atom.has(f))atom.set(f,1n<<BigInt(atom.size));
 const sparse=rules.map(c=>c.reduce((a,b)=>a|atom.get(b),0n)),tally={},per=[],maps=[];
 let negativeTotal=0,pencilsAdded=0;for(let i=0;i<mask.length;i++){for(let w=mask[i];w;w&=w-1)negativeTotal++;
   for(let w=pen[i]&~delta[i]&~oldBitmap[i];w;w&=w-1)pencilsAdded++;}
 if(negativeTotal!==439344||pencilsAdded!==144)throw Error('Incorrect final 439344 union');
 for(let i=0;i<36;i++){
  const legacy=oldSets[i],oldLive=oldDecode(legacy.bitmaps.final397544),oldDirect=oldDecode(legacy.bitmaps.raw_direct397544);
  const cnt={},rows=Object.fromEntries(['raw439344_direct','raw_new_general','raw_new_axis41','new_signed_consequence_conflict','matches_45_on_direct_facts','matches_45_after_inference','eligible439344_before_45','final439344','usable_without_inferred_orbits'].map(n=>[n,new Uint8Array(Math.ceil(legacy.domain/8))]));
  for(const g of M.geometry[i].values())for(let sig=0;sig<4;sig++){
   const bit=4*g.z+sig,u=sig>>1?M.neg[g.a]:g.a,v=sig&1?M.neg[g.v]:g.v;
   const facts=[...g.one.map(d=>d*V+u),...g.two.map(d=>d*V+v),...g.ss.map(d=>d*V)];
   const baseLive=!!test(oldLive,bit),previousDirect=!!test(oldDirect,bit),generalHit=facts.some(k=>test(delta,k)),pencilHit=facts.some(k=>test(pen,k)),direct=previousDirect||generalHit||pencilHit;
   const orbitKeys=[project(g.one[0],u),project(g.two[0],v),...g.ss.map(d=>d*V)];
   let signature=0n;for(const q of orbitKeys)signature|=atom.get(q)||0n;
   const clause0=signature!==0n&&sparse.some(m=>(m&signature)===m);
   const pending=orbitKeys.filter(k=>edges.has(k)),done=new Set(orbitKeys);let consequence=false,impliedNew=false;
   for(let k=0;k<pending.length;k++)for(const to of edges.get(pending[k])){
    if(done.has(to))continue;done.add(to);const d=Math.floor(to/V),t=to%V;
    if(M.base[d]===t)continue;impliedNew=true;
    for(const r of new Set([d,M.rep[M.plus(d,t)],M.rep[M.minus(d,t)]])){
     if(test(delta,r*V+t)||test(pen,r*V+t))consequence=true;
    }
    signature|=atom.get(to)||0n;if(edges.has(to))pending.push(to);
   }
   const clause=clause0||(signature!==0n&&sparse.some(m=>(m&signature)===m)),before=baseLive&&!direct&&!consequence,live=before&&!clause;
   const flags={original:true,prior397544:baseLive,raw439344_direct:direct,raw_new_general:generalHit,raw_new_axis41:pencilHit,new_signed_consequence_conflict:consequence,
    matches_45_on_direct_facts:clause0,matches_45_after_inference:clause,eligible439344_before_45:before,final439344:live,
    usable_without_inferred_orbits:live&&!impliedNew,final439344_with_inferred_orbits:live&&impliedNew,
    newly_directly_excluded_from397544:baseLive&&(!previousDirect)&&(pencilHit||generalHit),
    newly_excluded_by_conditional_cells_after_direct:baseLive&&!direct&&consequence,
    newly_excluded_by_45_after_other_filters:before&&clause,prior397544_and_matches_45:baseLive&&clause,
    overlap_new_direct_and_45_on_prior:baseLive&&(generalHit||pencilHit)&&clause};
   for(const [a,y]of Object.entries(flags))if(y){cnt[a]=(cnt[a]||0)+1;tally[a]=(tally[a]||0)+1;if(rows[a])rows[a][bit>>3]|=1<<(bit%8);}
  }
  maps.push({support:i,domain:legacy.domain,bitmaps:Object.fromEntries(Object.entries(rows).map(([a,b])=>[a,encode(b)]))});per.push({support:i,counts:cnt});
 }
 return {report:{sample:323,domain:167076,signed_negative_cells:negativeTotal,general_new_cells:41656,new_pencil_families:84,pencil_new_cells_after_general:pencilsAdded,prior_implications:217,additional_portable_clauses:45,totals:tally,per_support:per,ambient_solution:false},maps,mask};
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
const [pos,out]=process.argv.slice(2);if(!out)throw Error('Usage: node enumerate-439344-native-hosts.mjs POS OUTPUT');
const dir=join(pos,'template-bank','joint-independent','global-cap'),native=join(pos,'nonvector-plane-1','native-pair-census'),pencil=join(native,'pencil-41');
const input=readInputs(pos),inflate=s=>inflateSync(Buffer.from(s,'base64')),M=buildModel(input,inflate);
const s84=[...read(join(pencil,'fragment-intersections.json')).new_excluded,...read(join(pencil,'four-vector-planes.json')).added_excluded_values,read(join(pencil,'rank-seven-1775.json')).conditional_signed_sum[1]];
const result=updateAllNative(M,input,read(join(dir,'native-397544-masks.json')).per_support,inflate,previousBitmap(M,input,pos,inflate),read(join(pos,'short-domain','general-pair-forbidden-sums.json')),
  s84,read(join(native,'native-intersections.json')).certificates,read(join(dir,'forced-native-171.json')).clauses,inflate,b=>deflateSync(b,{level:9}).toString('base64'));
const hash=b=>createHash('sha256').update(b).digest('hex');result.report.signed_mask_sha256=hash(result.mask);
if(result.report.signed_mask_sha256!=='4175352d65ff12fbcff83540ee40b2b02b0832cbd8a4273046a71cd53525d7f8')throw Error('Wrong 439344 matrix');
mkdirSync(out,{recursive:true});const countText=JSON.stringify(result.report)+'\n';writeFileSync(join(out,'native-439344-counts.json'),countText);
writeFileSync(join(out,'native-439344-masks.json'),JSON.stringify({sample:323,encoding:'zlib then base64, LSB-first, local ID one is bit zero',counts_sha256:hash(countText),per_support:result.maps})+'\n');console.log(JSON.stringify(result.report.totals));
