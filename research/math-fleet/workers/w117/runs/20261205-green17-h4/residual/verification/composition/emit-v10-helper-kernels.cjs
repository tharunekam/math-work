/* Run in residual directory: node verification/composition/emit-v10-helper-kernels.cjs */
const fs=require('node:fs');
const paths=["inputs/formula.cnf","verification/archive-next-kernels/lifted-standalone-01.json","verification/initial-lift-combined/tape-00.json","verification/initial-lift-combined/tape-01.json","verification/initial-lift-combined/tape-02.json","verification/composition/v9-cross-tape-rup.json","verification/composition/v9-failed-literal-first240.json","verification/composition/v10-archive-tape-00.json","verification/composition/v10-archive-tape-01.json","verification/composition/v10-archive-tape-02.json","verification/composition/v10-archive-tape-03.json","verification/composition/v10-archive-tape-04.json","verification/composition/v10-archive-tape-05.json","verification/composition/v10-archive-tape-06.json","verification/composition/v10-combined-original.json"];
function emit(data,paths){
const A=(x,m)=>{if(!x)throw Error(m)},J=i=>JSON.parse(data[paths[i]]);
const orig=[null,...data[paths[0]].trim().split(/\r?\n/).slice(1).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1))],geo=[null];
function origin(k,c){A(JSON.stringify(orig[geo.length])===JSON.stringify(c),"geometry mismatch");geo.push(k)}
for(const [name,len,pol] of [["red",2,-1],["blue",16,1]])for(let d=1;d<=Math.floor(277/len);d++)for(let a=0;a<278-len*d;a++)origin("."+name+" "+(d-1)+" "+a,Array.from({length:len+1},(_,i)=>pol*(a+i*d+1)));
for(let d=1;d<=139;d++)origin(".pair "+(d-1),[-(279-2*d),-(279-d)]);origin(".end277",[-278]);origin(".end276",[-277]);origin(".witness",Array.from({length:15},(_,i)=>262+i));A(orig.length===21603&&geo.length===orig.length,"cnf");
const db=orig.slice(),tape=new Map();
function replay(D,c,h){let a=new Set(c.map(x=>-x));A(a.size===c.length&&!c.some(x=>a.has(x)),"clause");for(let j=0;j<h.length;j++){let d=D[h[j]];A(d&&!d.some(x=>a.has(x)),"invalid hint "+h[j]);let f=d.filter(x=>!a.has(-x));if(!f.length){A(j===h.length-1,"early conflict");return}A(f.length===1,"nonunit");a.add(f[0])}throw Error("no conflict")}
function add(c,h){replay(db,c,h);let id=db.length;db.push(c);tape.set(id,[c,h]);return id}
for(let [c,h] of J(1).steps)add(c,h);A(db.length===22125,"seed");
for(let i=2;i<=4;i++){let d=J(i);A(d.offset===db.length-1,"offset");for(let [c,h] of d.steps)add(c,h)}
A(db.length===23384,"lift");
for(let r of J(5).rows){let h=r.hints.map(x=>{A(x<23384||x>=24150,"conditional");return x>=24150?x-766:x});A(add(r.clause,h)===r.clause_id-766,"helper")}
let map=new Map();for(let r of J(6).rows){A(!r.conditional_dependencies.length,"conditional");map.set(r.clause_id,add(r.clause,r.hints.map(x=>{if(x<23687)return x;A(map.has(x),"missing");return map.get(x)})))}
A(db.length===23718,"prior rows");
for(let i=7;i<=13;i++){let d=J(i);A(d.first+2115===db.length,"chunk");for(let r of d.rows)A(add(r.clause,r.hints.map(x=>x>21602?x+2115:x))===r.clause_id+2115,"archive remap")}
A(db.length===26116,"combined");const newRows=J(14).rows;for(let r of newRows)A(add(r.clause,r.hints)===r.clause_id,"new");
const lit=x=>`(${Math.abs(x)-1}, ${x>0?"true":"false"})`,ls=x=>"["+Array.from(x).join(", ")+"]";
const entries=[],records=[];for(let r of newRows){
let original=new Set(),derived=new Set();function visit(id){if(id<=21602){original.add(id);return}if(derived.has(id))return;A(tape.has(id),"dependency");derived.add(id);for(let h of tape.get(id)[1])visit(h)}visit(r.clause_id);
let ids=[...original].sort((a,b)=>a-b),ds=[...derived].sort((a,b)=>a-b),guard=r.clause.map(x=>-x),D=[null,...ids.map(h=>orig[h]),...guard.map(x=>[x])],mapping=new Map(ids.map((x,i)=>[x,i+1])),trace=[];
for(let id of ds){let [c,h]=tape.get(id),hs=h.map(x=>{A(mapping.has(x),"missing sparse map");return mapping.get(x)});replay(D,c,hs);trace.push([c,hs]);mapping.set(id,D.length);D.push(c)}
let finalHints=[...guard.map((x,i)=>ids.length+i+1),mapping.get(r.clause_id)];replay(D,[],finalHints);trace.push([[],finalHints]);let origins=[...ids.map(x=>geo[x]),...guard.map(x=>".guard "+lit(x))];let line="  ⟨"+ls(guard.map(lit))+", "+ls(origins)+", "+ls(trace.map(([c,h])=>"("+ls(c.map(lit))+", "+ls(h)+")"))+"⟩";
let rec={clause_id:r.clause_id,probe_terminal:r.id,guard,steps:trace.length,hints:trace.reduce((a,x)=>a+x[1].length,0),original_origins:ids.length,derived_dependencies:ds.length-1};entries.push(line);records.push(rec)}
let groups=[],cur=[],cost=0;for(let i=0;i<entries.length;i++){if(cur.length&&(cost+records[i].hints>1800||cur.length===8)){groups.push(cur);cur=[];cost=0}cur.push(i);cost+=records[i].hints}if(cur.length)groups.push(cur);
let modules=groups.map((g,i)=>{let name="V10Helpers"+String(i).padStart(2,"0");let source=`import HistoricalMultiCore\n\nnamespace Green17Bridge.Historical.${name}\nopen Green17Bridge.Sparse\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\ndef entries : List Multipath := [\n${g.map(j=>entries[j]).join(",\n")}\n]\n\ntheorem provenance : entries.all Multipath.hasOrigins = true := by decide +kernel\ntheorem replays : entries.all Multipath.replays = true := by decide +kernel\ndef guards := entries.map Multipath.guard\ntheorem excludes : ∀ cube ∈ guards, ExcludesCube counterexampleCNF cube := by\n  exact exclude_multipath_group entries provenance replays\nend Green17Bridge.Historical.${name}\n#print axioms Green17Bridge.Historical.${name}.excludes\n`;return {name:name+".lean",source,ids:g.map(j=>records[j].clause_id)}});
return {records,modules,combined_original_replayed:tape.size,helper_count:records.length,kernel_verdict:null,root_proved:false}
}
const data=Object.fromEntries(paths.map(p=>[p,fs.readFileSync(p,'utf8')]));const result=emit(data,paths);for(const m of result.modules){const path='verification/v10-kernels/'+m.name;if(fs.existsSync(path)) {if(fs.readFileSync(path,'utf8')!==m.source)throw Error('source mismatch '+path)}else fs.writeFileSync(path,m.source)}console.log(JSON.stringify({...result,modules:result.modules.map(({source,...m})=>m)}));
