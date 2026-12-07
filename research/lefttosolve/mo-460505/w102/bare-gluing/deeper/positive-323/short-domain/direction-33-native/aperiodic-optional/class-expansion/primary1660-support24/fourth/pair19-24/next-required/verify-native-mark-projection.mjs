import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {fileURLToPath} from 'node:url';
import {geometry,codec} from './enumerate-required-native.mjs';

const read = p => JSON.parse(fs.readFileSync(p,'utf8'));
const here = path.dirname(fileURLToPath(import.meta.url));
const work = 'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323';
const req = p => read(path.join(here,p));
const root = p => read(path.join(work,p));
const result = req('native-mark-projection-114.json');
const bankdata = root('template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json');
const domain = root('short-domain/direction-33-native/fixed-host-quotient.json');
const G = geometry({bankdata,domain},codec);
const {N,code,arms,D,add,sub,rep,bank}=G;
const arr = x => Uint8Array.from(Buffer.from(x,'base64'));
const sha = b => createHash('sha256').update(b).digest('hex');
function requireThat(value,description) { if (!value) throw Error(description); }
const Q = arr(req('conditional-1575865-base.json').raw_base64);
const mark = (d,t) => { for (const a of arms(d,t)) { const i=a*N+t; Q[i>>3]|=1<<(i&7); } };
const banned = (d,t) => { const i=d*N+t;return Boolean(Q[i>>3]&(1<<(i&7))); };
const first = req('primary-136-signed-exclusions.json');
for(const c of [...first.first_group.map(x=>x.d*N+x.t),...first.additional_orbits])mark(Math.floor(c/N),c%N);
for(const [d,t]of [...req('world-95-complete.json').projection.fresh,...req('world-102-complete.json').signed_projection.fresh,
  [381,2059],...req('world-164-complete.json').signed_projection.fresh])mark(d,t);
for(const w of [185,107])for(const r of req('world-'+w+'-complete.json').projection.fresh)mark(r.least_axis,r.sum);
for(const o of req('conditional-seven-from-655.json').conditional_singletons)mark(Math.floor(o.forbidden/N),o.forbidden%N);
for(const r of req('world-103-complete.json').projection.fresh)mark(r.least_axis,r.sum);
requireThat(sha(Q)===result.previous_sha256,'conditioned input cube');
const four=req('world-107-native29-forced.json').bare_clauses.clauses;
const clauses=[...four,...req('bare-rare-world-133.json').records,...req('bare-four-native-worlds-655.json').records].map(r=>r.keys);
const primary=bank.get('7:1351'),original=new Set(primary.map(x=>code(...x)));
for(let d=1;d<N;d++)if(D[d]>=0)original.add(code(d,D[d]));
const corpus=new Map();
for(const [i,row]of clauses.entries())for(const c of row){if(!corpus.has(c))corpus.set(c,[]);corpus.get(c).push(i);}
const plan=req('plan-455-next-native-supports.json');
const frontier=Object.entries(plan.worlds).filter(([w])=>![102,164,185,107,103].includes(+w)).flatMap(([,rows])=>rows);
requireThat(frontier.length===400,'frozen parent scope');
const restrict=new Map([[7,new Set([1351])],[19,new Set(frontier.map(r=>+r.keys[2].split(':')[1]))],
  [24,new Set(frontier.map(r=>+r.keys[1].split(':')[1]))]]);
const active=Array.from({length:36},()=>[]),statistics={raw:0,root:0,signed:0,clause:0};
for(const [key,tab]of bank){
  statistics.raw++;
  const [s,id]=key.split(':').map(Number);
  if(restrict.has(s)&&!restrict.get(s).has(id)){statistics.root++;continue;}
  if(tab.some(([d,t])=>banned(d,t))){statistics.signed++;continue;}
  const facts=new Set([...original,...tab.map(x=>code(...x))]);
  const relevant=new Set([...facts].flatMap(c=>corpus.get(c)??[]));
  if([...relevant].some(i=>clauses[i].every(c=>facts.has(c)))){statistics.clause++;continue;}
  active[s].push({id,tab});
}
requireThat(statistics.raw===59984&&statistics.root===2214&&statistics.signed===37498&&statistics.clause===6,'original signed row partition');
requireThat(active.flat().length===20266&&active.every((r,i)=>r.length===result.stage_one_live_models[i]),'survivor extent');
const catalogue=domain.catalogue;
const marks=catalogue.specification.map((tri,s)=>{
 const P=tri.map((r,j)=>3*catalogue.rows[r].reduce((v,a)=>3*v+a,0)+(catalogue.phases[r]+Number(j===2))%3),t=P.reduce(add,0);
 const refs=[...new Set([rep[sub(P[0],P[1])],rep[sub(P[1],P[2])],rep[sub(P[2],P[0])],rep[t]])];
 requireThat(refs.length===4&&refs.every(d=>D[d]>0||banned(d,0)),'all four physical nonshort directions');
 requireThat(active[s].every(r=>refs.every(d=>r.tab.some(([a])=>a===d))),'marked support indexing');
 return refs;
});
function certifyFamily(c,s,h) {
 const d=Math.floor(c/N),t=c%N,A=arms(d,t);
 requireThat(t>0&&A.length===3&&Math.min(...A)===d&&A.every(a=>!banned(a,t)),'new long orbit');
 requireThat([...A,rep[t]].includes(h)&&marks[s].includes(h),'common nonshort point');
 for(const r of active[s])for(const [a,v] of r.tab)requireThat(v!==t||!A.includes(a),'native carrier unexpectedly retained');
 return active[s].length;
}
let checked=0;
for(const [c,s,h] of result.first_113_families)checked+=certifyFamily(c,s,h);
requireThat(checked===64240,'independent carrier comparisons');
for(const [c]of result.first_113_families)mark(Math.floor(c/N),c%N);
requireThat(sha(Q)===result.stage_one_sha256,'first projection');
const fixed=bank.get('5:3734');
const derivedPairs=root('template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-137/signed-pairs-2233.json').records.map(r=>r.slice(0,2));
const allClauses=clauses.concat(derivedPairs,req('conditional-31-native-relations.json').direction_pair_incompatibilities.clauses);
requireThat(active[19].length===result.arc_support19.length,'complete native support 19');
for(const r of active[19]){
 const proof=result.arc_support19.find(q=>q[0]===r.id)?.[1];requireThat(proof,'missing native support 19 alternative');
 const A=new Map(fixed),B=new Map(r.tab);
 if(proof.why==='different_sum')requireThat(A.get(proof.d)===proof.t&&B.get(proof.d)===proof.other&&proof.t!==proof.other,'signed clash');
 else if(proof.why==='three_collinear_shorts'){
  const H=new Set([1,...[...primary,...fixed,...r.tab].filter(([,t])=>t===0).map(([d])=>d)]);
  const [x,y,z]=proof.axes;
  requireThat(new Set(proof.axes).size===3&&proof.axes.every(a=>H.has(a))&&[rep[add(x,y)],rep[sub(x,y)]].includes(z),'short cap');
 }else if(proof.why==='excluded_signed_clause'){
  const facts=new Set([...original,...fixed.map(x=>code(...x)),...r.tab.map(x=>code(...x))]);
  requireThat(JSON.stringify(allClauses[proof.index])===JSON.stringify(proof.clause)&&proof.clause.every(c=>facts.has(c)),'earlier signed obstruction');
 }else throw Error('unexpected failure reason');
}
active[5]=active[5].filter(x=>x.id!==3734);
requireThat(active.flat().length===20265,'arc-retired model');
for(const [c,s,h]of result.final_family){certifyFamily(c,s,h);mark(Math.floor(c/N),c%N);}
requireThat(sha(Q)===result.result_sha256,'complete signed result');
console.log(JSON.stringify({original_native:statistics,complete_marks:marks.length,proved_families:114,
  explicit_signed_cells_added:342,remaining_native:active.flat().length,signed_sha256:sha(Q)}));

export {active,G,Q,original,marks,requireThat,read,req,root,codec,sha,mark,banned,certifyFamily};
