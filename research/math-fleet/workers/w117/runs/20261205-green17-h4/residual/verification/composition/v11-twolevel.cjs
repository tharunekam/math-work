/* Run from residual directory: node verification/composition/v11-twolevel.cjs */
const fs=require('node:fs');
const paths=["inputs/formula.cnf","frontier/historical-cover/HistoricalCover.lean","verification/composition/v9-cross-tape-corrected.json","verification/composition/v9-failed-literal-first240.json","verification/composition/v10-unconditional-lookahead.json","verification/composition/v10-combined-original.json","verification/v9-kernels/terminal-1846-replay.json","verification/composition/v11-archive-pack-00.json","verification/composition/v11-archive-pack-01.json","verification/composition/v11-archive-pack-02.json","verification/composition/v11-archive-pack-03.json"];
function run(data,paths){
const A=(x,m)=>{if(!x)throw Error(m)},J=i=>JSON.parse(data[paths[i]]);
const raw=data[paths[0]].trim().split(/\r?\n/);A(raw.shift().trim()==="p cnf 278 21602","header");
const db=[null,...raw.map(l=>l.trim().split(/\s+/).map(Number).slice(0,-1))];A(db.length===21603,"CNF length");
const tree={};for(const m of data[paths[1]].matchAll(/(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){const t=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g);A(t.join("")===m[2].replace(/\s/g,""),"tree syntax");let k=0;function parse(){const x=t[k++];if(x===".leaf")return null;if(x in tree)return tree[x];A(x==="("&&t[k++]===".split","tree parse");const v=Number(t[k++])+1,a=parse(),b=parse();A(t[k++]===")","tree close");return [v,a,b]}tree[m[1]]=parse();A(k===t.length,"tree trailing")}
const guards=[];function visit(t,g){if(!t){guards.push(g.slice().reverse());return}visit(t[1],[...g,t[0]]);visit(t[2],[...g,-t[0]])}visit(tree.historicalTree,[]);A(guards.length===2191&&JSON.stringify(guards[1846])===JSON.stringify(J(6).guard),"guard binding");A(new Set(guards.map(g=>g.slice().sort((a,b)=>a-b).join(","))).size===2191,"unique guards");
const val=(a,l)=>a[Math.abs(l)]*Math.sign(l);
function replay(c,h){const a=new Int8Array(279);for(const l of c){A(l&&Math.abs(l)<=278&&!a[Math.abs(l)],"bad conclusion");a[Math.abs(l)]=-Math.sign(l)}for(let i=0;i<h.length;i++){const d=db[h[i]];A(d,"missing hint");let n=0,u=0;for(const l of d){const v=val(a,l);A(v!==1,"satisfied hint "+h[i]);if(!v){n++;u=l}}if(n===0){A(i===h.length-1,"early conflict");return}A(n===1,"nonunit hint "+h[i]);a[Math.abs(u)]=Math.sign(u)}throw Error("missing conflict")}
function add(c,h){replay(c,h);db.push(c);return db.length-1}
for(let i=7;i<paths.length;i++)for(const r of J(i).rows)A(add(r.clause,r.hints)===r.clause_id,"tape id");
const seedCount=db.length-1;A(seedCount===24728,"seed count");
const corr=J(2),prev=J(3),v10a=J(4),v10b=J(5),covered=new Set([...corr.conditional_basis_ids,...prev.closed_ids,...v10b.new_ids]);A(covered.size===767,"prior coverage");
const priorTested=new Set([...prev.tested_ids,...v10a.tested_ids,...v10b.tested_ids]);
const occ=Array.from({length:557},()=>[]),lens=[0],units=[];for(let i=1;i<db.length;i++){const c=db[i];lens.push(c.length);if(c.length<=1)units.push(i);for(const l of c)occ[l+278].push(i)}
const rows=[],closed=new Set(),stats={initial_replayed:seedCount-21602,probes:0,failed:0,two_level_probes:0,initial_closure:0,post_closure:0};
function learn(c,h,id,kind,full){const no=add(c,h);lens.push(c.length);if(c.length<=1)units.push(no);for(const l of c)occ[l+278].push(no);rows.push({id,kind,clause_id:no,clause:c,hints:h,full_assumption_count:full});return no}
function prop(g){const a=new Int8Array(279),reason=new Int32Array(279),cnt=Uint16Array.from(lens),sat=new Uint8Array(db.length),q=units.slice(),hints=[];let conflict=0;
function assign(l,r){const v=Math.abs(l);A(!a[v],"repeat assignment");a[v]=Math.sign(l);reason[v]=r;for(const i of occ[l+278])sat[i]=1;for(const i of occ[-l+278])if(!sat[i]&&--cnt[i]<=1)q.push(i)}
for(const l of g)assign(l,0);for(let k=0;k<q.length;k++){const i=q[k];if(sat[i])continue;if(cnt[i]===0){conflict=i;hints.push(i);break}if(cnt[i]!==1)continue;const u=db[i].find(l=>!a[Math.abs(l)]);A(u,"unit mismatch");hints.push(i);assign(u,i)}
if(!conflict)return {a,cnt,sat};const used=new Set(),support=new Set();function trace(i){if(used.has(i))return;used.add(i);for(const l of db[i])if(val(a,l)===-1){const r=reason[Math.abs(l)];if(r)trace(r);else support.add(-l)}}trace(conflict);const c=g.filter(l=>support.has(l)).map(l=>-l),h=hints.filter(i=>used.has(i));A(h.at(-1)===conflict,"trace final");replay(c,h);return{c,h}}
function rank(p,n){const score=new Float64Array(279);for(let i=1;i<db.length;i++)if(!p.sat[i]&&p.cnt[i]>=2&&p.cnt[i]<=6){const w=2**(6-p.cnt[i]);for(const l of db[i])if(!p.a[Math.abs(l)])score[Math.abs(l)]+=w}return Array.from({length:278},(_,i)=>i+1).filter(x=>!p.a[x]&&score[x]>0).sort((a,b)=>score[b]-score[a]||a-b).slice(0,n)}
function scan(kind){let n=0;for(let id=0;id<guards.length;id++)if(!covered.has(id)&&!closed.has(id)){const g=guards[id],p=prop(g);if(p.c){learn(p.c,p.h,id,kind,g.length);closed.add(id);n++}}return n}
stats.initial_closure=scan("initial_v11");
const eligible=guards.map((g,i)=>i).filter(i=>!covered.has(i)&&!closed.has(i)&&!priorTested.has(i)).sort((a,b)=>guards[b].length-guards[a].length||a-b).slice(0,60);
for(const id of eligible){const g=guards[id];let p=prop(g);if(p.c){learn(p.c,p.h,id,"direct",g.length);closed.add(id);continue}
for(const x of rank(p,4)){let done=false;for(const l of [x,-x]){if(p.a[x])break;stats.probes++;let t=prop([...g,l]);
if(!t.c){for(const y of rank(t,3)){if(t.a[y])continue;for(const k of [y,-y]){if(t.a[y])break;stats.two_level_probes++;let s=prop([...g,l,k]);if(s.c){learn(s.c,s.h,id,"depth2",g.length+2);stats.failed++;t=prop([...g,l]);if(t.c)break}}if(t.c)break}}
if(!t.c)continue;learn(t.c,t.h,id,"depth1",g.length+1);stats.failed++;p=prop(g);if(p.c){learn(p.c,p.h,id,"closure",g.length);closed.add(id);done=true;break}}if(done)break}}
stats.post_closure=scan("post_v11");
return{scope:"V11 standalone exact original-only tape from archive modules 04–09; independent strict replay, two-level failed-literal proofs on 60 guards not in the previous three probe cohorts, complete residual propagation. Candidate guards never inserted as clauses.",seedCount,stats,rows,tested_ids:eligible,new_ids:[...closed].sort((a,b)=>a-b),candidate_union:covered.size+closed.size,remaining:2191-covered.size-closed.size,kernel_verdict:null,root_proved:false}
}
const data=Object.fromEntries(paths.map(p=>[p,fs.readFileSync(p,'utf8')]));console.log(JSON.stringify(run(data,paths)));
