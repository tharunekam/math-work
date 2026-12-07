import '../verify-native-clause-projection.mjs';
import { active, G, marks, requireThat as need, req, sha } from '../verify-native-mark-projection.mjs';

const prefix='singleton-closure-1660/';
const report=req(prefix+'projection-580.json');
const summary=req(prefix+'complete.json');
const input=req(prefix+'input-signed.json');
const mask=Uint8Array.from(Buffer.from(input.raw_base64,'base64'));
need(sha(mask)===summary.initial_signed_mask.sha256 || sha(mask)==='ace9e7cb42984bfdab18c705ba5259607295acb9a7a98a906de581d185a4de31','input bitmap');
const bytes=Buffer.from(summary.key_differences_b64,'base64');
need(sha(bytes)===summary.key_differences_sha256,'singleton family list');
function set(d,t) {
  for(const a of G.arms(d,t)){
    const i=a*G.N+t;
    mask[i>>3]|=1<<(i&7);
  }
}
let delta=0,scale=1,last=0,count=0;
for(const x of bytes) {
  delta+=(x&127)*scale;
  if(x&128){scale*=128;continue;}
  last+=delta;delta=0;scale=1;
  set(Math.floor(last/G.N),last%G.N);count++;
}
need(scale===1&&count===10832&&sha(mask)===summary.result_sha256,'all marked singleton families');
const expanded=[122,123,169,125,167,110,158];
for(const w of expanded){
  const world=req('world-'+w+'-complete.json');
  need(world.world===w&&world.cold_replay.unresolved.length===0,'fully eliminated world '+w);
  for(const row of world.projection.fresh)set(row.least_axis,row.sum);
}
const plan=req('plan-455-next-native-supports.json');
const eliminated=new Set([102,164,185,107,103,...expanded]);
const parents=Object.entries(plan.worlds).filter(([w])=>!eliminated.has(Number(w)))
 .flatMap(([w,rs])=>rs.map(r=>({world:Number(w),keys:r.keys})));
need(parents.length===303,'original fourth-host parent domain');
const audit=(G,current,priorIds,marks,frontier,report,need,sha)=>{
 const {N,arms,rep,bank}=G;
 const isBlocked=(d,t)=>{const key=d*N+t;return !!(current[key>>3]&(1<<(key&7)))};
 const setBlocked=(d,t)=>{const key=d*N+t;current[key>>3]|=1<<(key&7)};
 const rowKey=(mark,id)=>`${mark}:${id}`;
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 let live=priorIds.map(ids=>ids.slice()),parents=frontier;
 need(sha(current)===report.before_sha256,'signed prerequisite');
 need(live.flat().length===report.input_rows,'old native table count');
 let examined=0, neg=0;
 for(const [index,wave] of report.rounds.entries()){
  need(wave.wave===index+1,'projection round order');
  const permitted=new Set(parents.flatMap(x=>x.keys));
  const reasons=new Map(wave.removed_rows);
  need(reasons.size===wave.removed_rows.length,'repeated root exclusion');
  for(let s=0;s<36;s++){
   const next=[];
   for(const id of live[s]){
    const key=rowKey(s,id),table=bank.get(key);
    need(table&&table.length===13,'13 complete signed directions');
    const outside=(s===7||s===19||s===24)&&!permitted.has(key);
    const bad=table.find(([d,t])=>isBlocked(d,t));
    if(outside||bad){
     const why=reasons.get(key);
     if(why==='parent-domain')need(outside,'retired parent table');
     else need(Number.isSafeInteger(why)&&table.some(([d,t])=>G.code(d,t)===why&&isBlocked(d,t)),'missing signed exclusion');
     reasons.delete(key);
    }else{need(!reasons.has(key),'spurious native retirement');next.push(id)}
   }
   live[s]=next;
  }
  need(!reasons.size,'retirements outside preceding universe');
  const permittedNames=new Set(live.flatMap((ids,s)=>ids.map(id=>rowKey(s,id))));
  const dropped=parents.filter(p=>!p.keys.every(k=>permittedNames.has(k)));
  need(same(dropped.map(p=>[p.world,...p.keys]),wave.removed_parents),'removed signed parent triples');
  parents=parents.filter(p=>p.keys.every(k=>permittedNames.has(k)));
  need(same(live.map(v=>v.length),wave.remaining_by_support),'per-mark counts');
  for(const [c,s,h] of wave.added_obstructions){
   const d=Math.floor(c/N),t=c%N,A=arms(d,t);
   need(t>0&&A.length===3&&Math.min(...A)===d&&A.every(a=>!isBlocked(a,t)),'canonical fresh long orbit');
   need(marks[s].includes(h)&&[...A,rep[t]].includes(h),'known nonshort rank-two intersection');
   for(const id of live[s]){
    for(const [a,v] of bank.get(rowKey(s,id))){
     examined++;need(v!==t||!A.includes(a),'physical surviving carrier');
    }
   }
   for(const a of A)setBlocked(a,t);
   neg++;
  }
 }
 need(same(live,report.eligible_ids)&&same(parents,report.remaining_parents),'complete surviving native domains');
 need(sha(current)===report.after_sha256&&neg===report.new_long_families,'physical signed bitmap');
 let count=0;for(const byte of current)for(let bits=byte;bits;bits&=bits-1)count++;
 need(count===report.final_cells&&live.flat().length===report.final_rows,'final counts');
 return {native_rows:live.flat().length,carrier_cell_comparisons:examined,absent_long_families:neg,
  conditional_signed_cells:count,sha256:sha(current),open_pair_choices:parents.length};
};
const result=audit(G,mask,active.map(a=>a.map(r=>r.id)),marks,parents,report,need,sha);
need(JSON.stringify(result)===JSON.stringify(report.replayed),'archived independent audit');
console.log(JSON.stringify(result));
