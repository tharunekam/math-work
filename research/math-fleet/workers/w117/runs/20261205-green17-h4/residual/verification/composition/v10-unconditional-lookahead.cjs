/* Reproduce from residual directory at pinned input blobs: node verification/composition/v10-unconditional-lookahead.cjs */
const fs=require('node:fs');
const paths=["inputs/formula.cnf","frontier/historical-cover/HistoricalCover.lean","verification/archive-next-kernels/lifted-standalone-01.json","verification/initial-lift-combined/tape-00.json","verification/initial-lift-combined/tape-01.json","verification/initial-lift-combined/tape-02.json","verification/composition/v9-cross-tape-rup.json","verification/composition/v9-cross-tape-corrected.json","verification/composition/v9-failed-literal-first240.json","verification/v9-kernels/terminal-1846-replay.json"];
function compute(data,paths){
const A=(v,m)=>{if(!v)throw Error(m)},J=i=>JSON.parse(data[paths[i]]);
const raw=data[paths[0]].trim().split(/\r?\n/);A(raw.shift().trim()==="p cnf 278 21602","header");
const db=[null,...raw.map(l=>l.trim().split(/\s+/).map(Number).slice(0,-1))];A(db.length===21603,"CNF length");
const tree={};for(const m of data[paths[1]].matchAll(/(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){const t=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g);A(t.join("")===m[2].replace(/\s/g,""),"tree syntax");let k=0;function parse(){const x=t[k++];if(x===".leaf")return null;if(x in tree)return tree[x];A(x==="("&&t[k++]===".split","tree parse");const v=Number(t[k++])+1;const a=parse(),b=parse();A(t[k++]===")","tree close");return [v,a,b]}tree[m[1]]=parse();A(k===t.length,"tree trailing")}
const guards=[];function visit(t,g){if(!t){guards.push(g.slice().reverse());return}visit(t[1],[...g,t[0]]);visit(t[2],[...g,-t[0]])}visit(tree.historicalTree,[]);A(guards.length===2191,"tree count");A(JSON.stringify(guards[1846])===JSON.stringify(J(9).guard),"guard indexing");A(new Set(guards.map(g=>g.slice().sort((a,b)=>a-b).join(","))).size===2191,"unique guards");
const val=(a,l)=>a[Math.abs(l)]*Math.sign(l);
function replay(c,h){const a=new Int8Array(279);for(const l of c){A(l&&Math.abs(l)<=278&&!a[Math.abs(l)],"bad conclusion");a[Math.abs(l)]=-Math.sign(l)}for(let i=0;i<h.length;i++){const d=db[h[i]];A(d,"missing hint "+h[i]);let n=0,u=0;for(const l of d){const v=val(a,l);A(v!==1,"satisfied hint "+h[i]);if(!v){n++;u=l}}if(n===0){A(i===h.length-1,"early conflict");return}A(n===1,"nonunit hint "+h[i]);a[Math.abs(u)]=Math.sign(u)}throw Error("missing conflict")}
function add(c,h){replay(c,h);db.push(c);return db.length-1}
for(const [c,h] of J(2).steps)add(c,h);A(db.length-1===22124,"seed count");
for(let i=3;i<=5;i++){let d=J(i);A(d.offset===db.length-1,"tape offset");for(const [c,h] of d.steps)add(c,h)}A(db.length-1===23383,"lift count");
const old=J(6),corr=J(7),prev=J(8);for(const r of old.rows){const h=r.hints.map(x=>{A(x<23384||x>=24150,"conditional helper dependency");return x>=24150?x-766:x});A(add(r.clause,h)===r.clause_id-766,"helper ID")}
A(db.length-1===23686,"helper count");
const map=new Map();let priorSkipped=0;for(const r of prev.rows){const h=[];let ok=true;for(const x of r.hints){if(x<23687)h.push(x);else if(map.has(x))h.push(map.get(x));else{ok=false;break}}if(ok){A(r.conditional_dependencies.length===0,"unexpected prior dependency");map.set(r.clause_id,add(r.clause,h))}else priorSkipped++}
const seedCount=db.length-1,covered=new Set([...corr.conditional_basis_ids,...prev.closed_ids]);A(covered.size===767,"prior coverage");const tested=new Set(prev.tested_ids),occ=Array.from({length:557},()=>[]),lens=[0],units=[];for(let i=1;i<db.length;i++){const c=db[i];lens.push(c.length);if(c.length<=1)units.push(i);for(const l of c)occ[l+278].push(i)}
const rows=[],closed=new Set(),counts={direct:0,failed:0,probes:0,strict_replays:0,initial_replayed:seedCount-21602,priorSkipped};
function learn(c,h,id,kind,full){const no=add(c,h);counts.strict_replays++;lens.push(c.length);if(c.length<=1)units.push(no);for(const l of c)occ[l+278].push(no);rows.push({id,kind,clause_id:no,clause:c,hints:h,full_assumption_count:full});return no}
function prop(g){const a=new Int8Array(279),reason=new Int32Array(279),cnt=Uint16Array.from(lens),sat=new Uint8Array(db.length),q=units.slice(),hints=[];let conflict=0;
function assign(l,r){const v=Math.abs(l),s=Math.sign(l);A(!a[v],"repeat assignment");a[v]=s;reason[v]=r;for(const i of occ[l+278])sat[i]=1;for(const i of occ[-l+278])if(!sat[i]){if(--cnt[i]<=1)q.push(i)}}
for(const l of g)assign(l,0);
for(let k=0;k<q.length;k++){const i=q[k];if(sat[i])continue;if(cnt[i]===0){conflict=i;hints.push(i);break}if(cnt[i]!==1)continue;let u=0;for(const l of db[i])if(!a[Math.abs(l)]){u=l;break}A(u,"unit mismatch");hints.push(i);assign(u,i)}
if(!conflict)return {a,cnt,sat};
const used=new Set(),support=new Set();function trace(i){if(used.has(i))return;used.add(i);for(const l of db[i])if(val(a,l)===-1){const v=Math.abs(l),r=reason[v];if(r)trace(r);else support.add(-l)}}
trace(conflict);const c=g.filter(l=>support.has(l)).map(l=>-l),h=hints.filter(i=>used.has(i));A(h.at(-1)===conflict,"trace final");replay(c,h);return{c,h}
}
const eligible=guards.map((g,i)=>i).filter(i=>!covered.has(i)&&!tested.has(i)).sort((a,b)=>guards[b].length-guards[a].length||a-b).slice(0,240);
for(const id of eligible){const g=guards[id];let p=prop(g);if(p.c){learn(p.c,p.h,id,"direct",g.length);closed.add(id);counts.direct++;continue}const score=new Float64Array(279);for(let i=1;i<db.length;i++)if(!p.sat[i]&&p.cnt[i]>=2&&p.cnt[i]<=6){const w=2**(6-p.cnt[i]);for(const l of db[i])if(!p.a[Math.abs(l)])score[Math.abs(l)]+=w}const v=Array.from({length:278},(_,i)=>i+1).filter(x=>!p.a[x]&&score[x]>0).sort((a,b)=>score[b]-score[a]||a-b).slice(0,4);for(const x of v){let done=false;for(const l of [x,-x]){if(p.a[x])break;counts.probes++;const t=prop([...g,l]);if(!t.c)continue;learn(t.c,t.h,id,"failed_literal",g.length+1);counts.failed++;p=prop(g);if(p.c){learn(p.c,p.h,id,"closure",g.length);closed.add(id);done=true;break}}if(done)break}}
const after=guards.map((g,i)=>i).filter(i=>!covered.has(i)&&!closed.has(i));for(const id of after){const p=prop(guards[id]);if(p.c){learn(p.c,p.h,id,"post_propagation",guards[id].length);closed.add(id)}}
return {scope:"Unconditional original-CNF only. No candidate blocking clauses or SAT solver. Dependency-minimized failed-literal hints on 240 previously unprobed residual guards, followed by complete residual propagation. Exact +1 DIMACS offset, positive-first DFS IDs, leaf-first guards. Partial helpers not counted.",seedCount,priorRowMap:[...map],priorCoverage:covered.size,tested_ids:eligible,counts,rows,new_ids:[...closed].sort((a,b)=>a-b),candidate_union:covered.size+closed.size,remaining:2191-covered.size-closed.size,kernel_verdict:null,root_proved:false}
}
const data=Object.fromEntries(paths.map(p=>[p,fs.readFileSync(p,'utf8')]));
console.log(JSON.stringify(compute(data,paths)));
