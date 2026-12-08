// Usage: node v20-conditional-cdcl.cjs <residual-directory>
const fs=require('fs'),path=require('path');
const work=function work(cnf,tree,v18,inv,v19,siblings,ledger){
const assert=(v,m)=>{if(!v)throw Error(m)};
const db=cnf.trim().split(/\n/).slice(1).map(l=>{let a=l.trim().split(/\s+/).map(Number);assert(a.pop()===0,"dimacs");return a});assert(db.length===21602,"original size");
const defs={};for(const m of tree.matchAll(/(?:private )?def (part\d+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){let t=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g),i=0;assert(t.join("")===m[2].replace(/\s/g,""),"syntax");function parse(){let x=t[i++];if(x===".leaf")return null;if(x in defs)return defs[x];assert(x==="("&&t[i++]===".split","constructor");let v=Number(t[i++])+1,y=parse(),n=parse();assert(t[i++]===")","close");return [v,y,n]}defs[m[1]]=parse();assert(i===t.length,"suffix")}
const guards=[];function visit(t,g){if(t===null){guards.push(g.slice().reverse());return}visit(t[1],[...g,t[0]]);visit(t[2],[...g,-t[0]])}visit(defs.historicalTree,[]);assert(guards.length===2191,"tree size");
const original=db.slice();
function check(d,c,h){let a=new Set(c.map(x=>-x));assert(a.size===c.length&&[...a].every(x=>!a.has(-x)),"contradictory conclusion");for(let i=0;i<h.length;i++){const r=d[h[i]-1];assert(r&&h[i]>0&&!r.some(x=>a.has(x)),"bad hint "+h[i]);let u=r.filter(x=>!a.has(-x));if(!u.length){assert(i+1===h.length,"early conflict");return}assert(u.length===1,"nonunit");a.add(u[0])}throw Error("missing contradiction")}
for(const r of [...v18.seed,...v18.rows]){assert(r.id===db.length+1,"seed id");check(db,r.clause,r.hints);db.push(r.clause)}
assert(db.length===v19.original_only_end,"original end");
for(const r of v19.geometric_supports){assert(r.id===db.length+1&&r.clause.every(x=>guards[r.terminal].includes(-x)),"geo bind");db.push(r.clause)}
for(const r of v19.unit_supports){assert(r.id===db.length+1&&r.clause.every(x=>guards[r.terminal].includes(-x)),"unit bind");check(original,r.clause,r.hints);db.push(r.clause)}
const known=new Set(inv.union_ids),ids=new Set();assert(known.size===1061,"inventory");
for(const b of v19.basis){assert(b.id===db.length+1&&known.has(b.terminal)&&!ids.has(b.terminal),"basis");db.push(guards[b.terminal].map(x=>-x));ids.add(b.terminal)}
assert(ids.size===known.size&&v19.eightId===db.length+1&&JSON.stringify(v19.eight)===JSON.stringify([-262,-249,-230,-166,-191,-204,-205,-170]),"eight");db.push(v19.eight);
assert(db.length===v19.baseEnd,"base end");
for(const r of v19.rows){assert(r.id===db.length+1&&r.kind==="parent"&&JSON.stringify(r.clause)===JSON.stringify(r.prefix.map(x=>-x)),"parent row");check(db,r.clause,r.hints);db.push(r.clause)}
assert(db.length===24431,"v19 end");
const key=c=>[...c].sort((a,b)=>a-b).join(","),siblingKeys=new Set(siblings.map(key)),frozenKeys=new Set(ledger.map(r=>key(r.cube)));
assert(siblingKeys.size===580&&frozenKeys.size===488,"cohort size");
function solver(guard,budget){
 const n=278, d=db.concat(guard.map(l=>[l])),base=d.length,watch=Array.from({length:2*n+1},()=>[]),w0=[],w1=[],value=new Int8Array(n+1),level=new Int16Array(n+1),reason=new Int32Array(n+1),phase=new Int8Array(n+1),activity=new Float64Array(n+1),trail=[],limits=[],learned=[];let q=0,conflicts=0,decisions=0,inc=1;
 const val=l=>value[Math.abs(l)]*(l>0?1:-1);
 function enqueue(l,r){const v=Math.abs(l);if(value[v])return val(l)>0;value[v]=l>0?1:-1;level[v]=limits.length;reason[v]=r;phase[v]=value[v];trail.push(l);return true}
 function attach(i){const c=d[i-1];if(c.length>=2){w0[i]=0;w1[i]=1;watch[c[0]+n].push(i);watch[c[1]+n].push(i)}}
 let initial=0;for(let i=1;i<=base;i++){const c=d[i-1];for(const l of c)activity[Math.abs(l)]+=1/Math.max(1,c.length);attach(i);if(c.length===0)initial=i;else if(c.length===1&&!enqueue(c[0],i))initial=i}
 function prop(){while(q<trail.length){const l=-trail[q++],ws=watch[l+n];for(let k=0;k<ws.length;){const i=ws[k],c=d[i-1];let a=w0[i],b=w1[i],first=c[a]===l;assert(first||c[b]===l,"watch invariant");let other=first?b:a;if(val(c[other])>0){k++;continue}let move=-1;for(let j=0;j<c.length;j++)if(j!==a&&j!==b&&val(c[j])>=0){move=j;break}if(move>=0){if(first)w0[i]=move;else w1[i]=move;ws[k]=ws[ws.length-1];ws.pop();watch[c[move]+n].push(i);continue}if(val(c[other])<0)return i;if(!enqueue(c[other],i))throw Error("enqueue conflict");k++}}return 0}
 function backtrack(to){if(limits.length<=to)return;const stop=limits[to];for(let j=trail.length-1;j>=stop;j--){let v=Math.abs(trail[j]);value[v]=0;level[v]=0;reason[v]=0}trail.length=stop;limits.length=to;q=Math.min(q,stop)}
 function analyze(confl){const seen=new Uint8Array(n+1),cl=[0];let open=0,p=0,j=trail.length-1,ci=confl;do{assert(ci>0,"missing reason");for(const l of d[ci-1]){const v=Math.abs(l);if(v===Math.abs(p)||seen[v]||level[v]===0)continue;seen[v]=1;activity[v]+=inc;if(level[v]===limits.length)open++;else cl.push(l)}while(j>=0&&!seen[Math.abs(trail[j])])j--;assert(j>=0,"analysis trail");p=trail[j--];seen[Math.abs(p)]=0;open--;ci=reason[Math.abs(p)]}while(open>0);cl[0]=-p;let back=0,hi=1;for(let k=1;k<cl.length;k++)if(level[Math.abs(cl[k])]>back){back=level[Math.abs(cl[k])];hi=k}if(cl.length>1)[cl[1],cl[hi]]=[cl[hi],cl[1]];inc/=0.95;if(inc>1e80){for(let v=1;v<=n;v++)activity[v]*=1e-80;inc*=1e-80}return {cl,back}}
 function hints(cl,confl){const a=new Map(cl.map(l=>[Math.abs(l),-l])),h=[];function require(l){const v=Math.abs(l);if(a.has(v)){assert(a.get(v)===l,"proof opposite");return}assert(val(l)>0&&reason[v]>0,"proof missing antecedent "+l);const r=reason[v];for(const x of d[r-1])if(x!==l)require(-x);h.push(r);a.set(v,l)}for(const l of d[confl-1])require(-l);h.push(confl);check(d,cl,h);return h}
 function finish(status){return {status,conflicts,decisions,learned,base,assigned:trail.length}}
 if(initial){const cl=[],h=hints(cl,initial);learned.push({id:d.length+1,clause:cl,hints:h});return finish("unsat")}
 let restartAt=100,restartStep=100;
 while(true){const confl=prop();if(confl){conflicts++;if(limits.length===0){const cl=[],h=hints(cl,confl);learned.push({id:d.length+1,clause:cl,hints:h});return finish("unsat")}const {cl,back}=analyze(confl),h=hints(cl,confl);learned.push({id:d.length+1,clause:cl,hints:h});d.push(cl);attach(d.length);backtrack(back);assert(enqueue(cl[0],d.length),"asserting");if(conflicts>=budget)return finish("budget");if(conflicts>=restartAt&&limits.length>0){backtrack(0);restartStep=Math.ceil(restartStep*1.2);restartAt+=restartStep;}continue}
 let best=0;for(let v=1;v<=n;v++)if(!value[v]&&(!best||activity[v]>activity[best]))best=v;
 if(!best){assert(d.every(c=>c.some(l=>val(l)>0)),"invalid model");return {...finish("sat"),model:Array.from(value)}}
 limits.push(trail.length);decisions++;enqueue((phase[best]||-1)*best,0)}
}
const eligible=[];for(let i=0;i<guards.length;i++)if(!known.has(i)&&siblingKeys.has(key(guards[i]))&&!frozenKeys.has(key(guards[i])))eligible.push(i);
assert(eligible.length>0,"eligible");eligible.sort((a,b)=>guards[b].length-guards[a].length||a-b);
const results=[];for(const terminal of eligible.filter(i=>![1950,1951,1952].includes(i)).slice(0,2)){
const guard=guards[terminal],res=solver(guard,1800),localBase=db.length+guard.length;assert(res.base===localBase,"local base");
const local=db.concat(guard.map(l=>[l]));for(const r of res.learned){assert(r.id===local.length+1,"local id");check(local,r.clause,r.hints);local.push(r.clause)}
// Preserve exact closure's transitive slice, or the 12 shortest learned clauses and their dependencies.
const need=new Set(),byId=new Map(res.learned.map(r=>[r.id,r]));function take(id){if(id<=localBase||need.has(id))return;const r=byId.get(id);assert(r,"missing dependency");need.add(id);for(const h of r.hints)take(h)}
const selected=res.status==="unsat"?[res.learned.at(-1).id]:[...res.learned].sort((a,b)=>a.clause.length-b.clause.length||a.id-b.id).slice(0,12).map(r=>r.id);
for(const id of selected)take(id);
const lifted=db.slice(),mapping=new Map(),rows=[];for(const r of res.learned){if(!need.has(r.id))continue;const cl=[...r.clause,...guard.map(l=>-l)];assert(new Set(cl).size===cl.length,"lift overlap");const h=r.hints.filter(i=>i<=db.length||i>localBase).map(i=>i<=db.length?i:mapping.get(i));check(lifted,cl,h);const id=lifted.length+1;mapping.set(r.id,id);lifted.push(cl);rows.push({id,clause:cl,hints:h,local_id:r.id})}
if(res.status==="unsat")assert(key(rows.at(-1).clause)===key(guard.map(x=>-x)),"terminal conclusion");
const fresh=db.slice();for(const r of rows){assert(r.id===fresh.length+1,"lift replay");check(fresh,r.clause,r.hints);fresh.push(r.clause)}
results.push({terminal,guard,status:res.status,conflicts:res.conflicts,decisions:res.decisions,learned:res.learned.length,selected_local: selected,retained_rows:rows.length,retained_hints:rows.reduce((s,r)=>s+r.hints.length,0),rows,model:res.model??null});
if(res.status==="sat")break;
}
return {scope:"V21 deterministic 1-UIP CDCL on next two disjoint nonfrozen original sibling terminals using the explicit conditional V19 basis, not a repeat of the original depth-9/12 search. Every learned clause local RUP replayed; selected dependency closure lifted and independently replayed twice with exact guard discharge. Conditional basis is not yet fully kernel verified.",basis_count:db.length,eligible_count:eligible.length,cohort:results.map(r=>r.terminal),budget_per_guard:1800,results,complete_conditional_exclusions:results.filter(r=>r.status==="unsat").map(r=>r.terminal),root_proved:false,kernel_verdict:null};
};
const paths=["inputs/formula.cnf","frontier/historical-cover/HistoricalCover.lean","verification/composition/v18-support-minimization.json","verification/composition/global-reconciled-inventory-v19.json","verification/composition/v19-global-parent-composition.json","frontier/historical-cover/remaining-siblings.json","inputs/ledger.json"];
const data=paths.map(p=>fs.readFileSync(path.join(process.argv[2],p),'utf8'));
console.log(JSON.stringify(work(data[0],data[1],...data.slice(2).map(JSON.parse)),null,2));
