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
function nativeCrosswalk(M,input,suite,inflate,encode){
 const V=2187,size=Math.ceil(V*V/8),kind=new Uint8Array(V*V),sumMasks=new Uint8Array(size);
 function addLayer(bitmap,stage,disjoint){
  if(bitmap.length!==size)throw Error('Bad bitmap length');
  for(let i=0;i<size;i++)for(let w=bitmap[i];w;w&=w-1){
   let bit=Math.log2(w&-w),key=8*i+bit;if(key>=V*V)throw Error('Out of range');
   if(disjoint&&kind[key])throw Error('Overlapping layers');if(!kind[key])kind[key]=stage;sumMasks[i]|=1<<bit;
  }}
 function addCell(d,t,stage){const k=d*V+t;if(kind[k])throw Error('Repeating supplemental cell');kind[k]=stage;sumMasks[k>>3]|=1<<(k%8);}
 function arms(d,t){return t?[d,M.rep[M.plus(d,t)],M.rep[M.minus(d,t)]]:[d];}
 const code=(d,t)=>Math.min(...arms(d,t))*V+t;
 for(const m of input.masks)addLayer(inflate(m.bitmask_zlib_base64),1,false);
 for(const d of [750,778,806])addCell(d,28,1);
 for(const [d,t]of suite.p1_296)for(const u of arms(d,t))addCell(u,t,2);
 for(const a of [901,1011,1367])addCell(a,709,3);
 addLayer(inflate(suite.post340.bitmask_zlib_base64),4,true);
 for(const [d,t]of suite.native21)for(const u of arms(d,t))addCell(u,t,5);
 for(const t of suite.pencil97)for(const u of arms(41,t))addCell(u,t,6);
 const primaryBitmap=sumMasks.slice();
 addLayer(inflate(suite.affine234.bitmask_zlib_base64),7,true);
 const layers=new Array(8).fill(0);for(const x of kind)if(x)layers[x]++;
 if(layers.slice(1).join(',')!=='394577,888,3,1020,63,291,702')throw Error('Unexpected signed exclusions');
 for(const d of M.pg)if(M.base[d]>=0&&kind[d*V+M.base[d]])throw Error('Native Bose specimen already excluded');
 const implications=new Map,distinct=new Set,initialTriggers=new Set();
 for(const row of suite.certificates)if(row.end===null)for(const [b,t]of row.newFacts){
  const from=code(M.rep[row.d],row.t),to=code(M.rep[b],t),signature=from+','+to;if(distinct.has(signature))continue;
  distinct.add(signature);if(!implications.has(from))implications.set(from,[]);implications.get(from).push(to);
 }
 if(distinct.size!==217)throw Error('Wrong implication census');
 for(const r of M.pg)if(M.base[r]>=0&&implications.has(code(r,M.base[r])))initialTriggers.add(code(r,M.base[r]));
 if(initialTriggers.size)throw Error('Base implications require unconditional preprocessing');
 const never=new Set([...input.root.certified_nonshort,52,...M.fixedNS]);
 const clauses=input.clauseRows.map(c=>c.required_extra_projective_defects.map(([r,t])=>r*V+t));
 const caps=(a,b,c)=>M.rest(a,b).includes(c);
 function implied(start,facts){
  let Q=[...new Set(start.filter(x=>implications.has(x)))];
  if(!Q.length)return {active:false,forced:[],rejected:null,newSigned:false,extra396:false,extra397:false,visited:0};
  const assigned=new Int16Array(M.base),holes=new Set,shorts=new Set([1]),processed=new Set;
  for(const [r,t]of facts){if(assigned[r]>=0&&assigned[r]!==t)throw Error('Inconsistent original host');assigned[r]=t;if(t)holes.add(M.rep[t]);else shorts.add(r);}
  let extra396=false,extra397=false,rejected=null,forced=[],visited=0;
  for(let i=0;i<Q.length&&!rejected;i++){
   const from=Q[i];if(processed.has(from))continue;processed.add(from);
   for(const to of implications.get(from)||[]){visited++;
    const b=Math.floor(to/V),u=to%V,dirs=arms(b,u);
    if(dirs.some(r=>assigned[r]>=0&&assigned[r]!==u)){rejected='contradicts an assigned signed line';break;}
    if(dirs.every(r=>assigned[r]===u))continue;
    if((u===0&&(never.has(b)||holes.has(b)))||(u&&assigned[M.rep[u]]===0)){rejected='long support requires a nonshort hole';break;}
    if(!u&&[...shorts].some(x=>[...shorts].some(y=>x<y&&caps(x,y,b)))){rejected='collinear short directions';break;}
    for(const d of dirs){assigned[d]=u;let c=kind[d*V+u];if(c&&c<=6)extra396=true;if(c)extra397=true;}
    if(u)holes.add(M.rep[u]);else shorts.add(b);forced.push(to);if(implications.has(to))Q.push(to);
   }
  }
  if(!rejected&&forced.length&&clauses.some(c=>c.every(key=>assigned[Math.floor(key/V)]===key%V)))rejected='instantiates a prior sparse obstruction';
  return {active:true,forced,rejected,newSigned:forced.length>0,extra396,extra397,visited};
 }
 const tally={},per=[],profiles=new Map,masks=[],hitNative=new Array(8).fill(0),hitViable=new Array(8).fill(0);let signedCount=0;
 const count=(m,k)=>m[k]=(m[k]||0)+1;
 for(let i=0;i<36;i++){const domain=input.cross.per_orbit[i].counts.signed_domain,oldCross=inflate(input.cross.per_orbit[i].signed_masks.survives_all_three),nbytes=Math.ceil(domain/8);
  const g={};const sets=Object.fromEntries(['prior_394577_eligible','raw_direct396842','raw_direct397544','raw_implication_active','raw_implication_logical_conflict','raw_implication396842_extra_conflict','raw_implication397544_extra_conflict','final396842','final397544'].map(k=>[k,new Uint8Array(nbytes)]));
  const register=(key,bit)=>{sets[key][bit>>3]|=1<<(bit%8);};
  for(const geom of M.geometry[i].values())for(let p=0;p<4;p++){
   const bit=4*geom.z+p,id=bit+1,u=(p>>1)?M.neg[geom.a]:geom.a,v=(p&1)?M.neg[geom.v]:geom.v;
   const facts=[...geom.one.map(d=>[d,u]),...geom.two.map(d=>[d,v]),...geom.ss.map(d=>[d,0])];
   const flags=new Uint8Array(8);for(const [d,t]of facts)flags[kind[d*V+t]]=1;
   const old=!!(oldCross[bit>>3]&(1<<(bit%8))),eligible=M.byId[i].has(id);
   const imp=implied([code(geom.one[0],u),code(geom.two[0],v),...geom.ss.map(d=>code(d,0))],facts);
   const direct396=!!flags.slice(1,7).some(Boolean),direct397=direct396||!!flags[7];
   const ok396=eligible&&!direct396&&!imp.rejected&&!imp.extra396,ok397=eligible&&!direct397&&!imp.rejected&&!imp.extra397;
   const options={original:true,historical_three_filters_survive:old,prior_394577_eligible:eligible,raw_direct396842:direct396,raw_direct397544:direct397,raw_implication_active:imp.active,
    raw_implication_new_known_line:imp.newSigned,raw_implication_logical_conflict:!!imp.rejected,
    raw_implication396842_extra_conflict:imp.extra396,raw_implication397544_extra_conflict:imp.extra397,
    final396842:ok396,final397544:ok397,
    newly_excluded396842_from_prior:eligible&&!ok396,newly_excluded397544_from_prior:eligible&&!ok397,
    direct396842_new_from_prior:eligible&&direct396,direct397544_new_from_prior:eligible&&direct397,
    implied396842_after_direct:eligible&&!direct396&&!!(imp.rejected||imp.extra396),implied397544_after_direct:eligible&&!direct397&&!!(imp.rejected||imp.extra397),
    implications_active_in_prior:eligible&&imp.active,implications_active_and_surviving397544:ok397&&imp.active};
   for(const [k,val]of Object.entries(options))if(val){count(g,k);count(tally,k);if(sets[k])register(k,bit);}
   for(let n=1;n<8;n++)if(flags[n]){hitNative[n]++;if(eligible)hitViable[n]++;}
   if(imp.active){const key=JSON.stringify([imp.forced,imp.rejected,imp.extra396,imp.extra397,imp.visited]);
    if(!profiles.has(key))profiles.set(key,{frequency:0,prior_eligible:0,final_396842:0,final_397544:0,first_example:[i,id]});const q=profiles.get(key);q.frequency++;if(eligible)q.prior_eligible++;if(ok396)q.final_396842++;if(ok397)q.final_397544++;}
   signedCount++;
  }
  if(g.original!==domain)throw Error('Missed original native signing');
  per.push({support:i,domain,counts:g});masks.push({support:i,domain,bitmaps:Object.fromEntries(Object.entries(sets).map(([k,b])=>[k,encode(b)]))});
 }
 if(signedCount!==167076)throw Error('Incomplete original census');
 return {report:{sample:323,domain:signedCount,mask_stage_new_cells:layers.slice(1),stage_hits_all_signings:hitNative.slice(1),stage_hits_on_prior_eligible:hitViable.slice(1),totals:tally,
  per_support:per,implication_outcome_profiles:[...profiles.entries()].map(([k,v])=>({...v,outcome:JSON.parse(k)})),implication_count:distinct.size,ambient_solution:false},masks,primaryBitmap,newestBitmap:sumMasks};
}
const [pos,outdir]=process.argv.slice(2);if(!outdir)throw Error('Usage: node enumerate-latest-native-hosts.mjs POS OUTPUT_DIRECTORY');
const input=readInputs(pos),inf=s=>inflateSync(Buffer.from(s,'base64')),M=buildModel(input,inf);
const nativeDir=join(pos,'nonvector-plane-1','native-pair-census'),dir=join(pos,'template-bank','joint-independent','global-cap'),short=join(pos,'short-domain');
const base=read(join(dir,'p1-pairs-versus-six-packings.json')),b=Buffer.from(base.packed_orbit_representatives,'base64'),p1_296=[];
for(let i=0;i<b.length;i+=3)p1_296.push([16*b[i]+(b[i+1]>>4),(b[i+1]&15)*256+b[i+2]]);
const ci=read(join(nativeDir,'native-intersections.json'));
const suite={p1_296,post340:read(join(short,'post-p1-class-orbits.json')),native21:ci.unique_new_forbidden_orbits,
 pencil97:read(join(nativeDir,'pencil-41','census.json')).new_obstructions,affine234:read(join(short,'post-p1-affine-orbits.json')),certificates:ci.certificates};
const ans=nativeCrosswalk(M,input,suite,inf,b=>deflateSync(b,{level:9}).toString('base64'));
const hash=b=>createHash('sha256').update(b).digest('hex');
ans.report.primary_mask_sha256=hash(ans.primaryBitmap);ans.report.newest_mask_sha256=hash(ans.newestBitmap);
if(ans.report.primary_mask_sha256!=='1aaf27fb272b772b479fc5b18fcffb752bd8a9e83fdd4a5511755e7443f22c27'||
  ans.report.newest_mask_sha256!=='2daf59bafd0e72a56f964f019ea6955986e2851dd962d56aa9b4571dbbbd45d2')throw Error('Defect mask provenance mismatch');
mkdirSync(outdir,{recursive:true});writeFileSync(join(outdir,'native-397544-counts.json'),JSON.stringify(ans.report)+'\n');
writeFileSync(join(outdir,'native-397544-masks.json'),JSON.stringify({sample:323,encoding:'zlib then base64; least significant bit first; bit zero is canonical local signed ID one',counts_sha256:hash(Buffer.from(JSON.stringify(ans.report)+'\n')),per_support:ans.masks})+'\n');console.log(JSON.stringify(ans.report.totals));
