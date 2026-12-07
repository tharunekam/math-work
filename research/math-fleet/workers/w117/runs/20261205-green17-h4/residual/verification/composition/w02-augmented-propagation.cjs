// Run: node w02-augmented-propagation.cjs <residual-directory>
const fs=require("fs"),path=require("path");
const prove=function prove(cnf,tree,v18,minimized,units,prior){
const assert=(x,m)=>{if(!x)throw Error(m)};
const db=cnf.split(/\r?\n/).filter(l=>l.trim()&&!/^[cp]/.test(l.trim())).map(l=>{let a=l.trim().split(/\s+/).map(Number);assert(a.pop()===0,"DIMACS terminator");return a});
assert(db.length===21602,"CNF count");
const defs={};for(const m of tree.matchAll(/(?:private )?def (part\d+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){let t=m[2].match(/\.split|\.leaf|part\d+|\d+/g),i=0;function parse(){let x=t[i++];if(x===".leaf")return null;if(x===".split")return [Number(t[i++])+1,parse(),parse()];assert(x in defs,"unknown tree ref "+x);return defs[x]}defs[m[1]]=parse();assert(i===t.length,"tree trailing tokens")}
const guards=[];function visit(t,g){if(t===null){guards.push(g.slice().reverse());return}visit(t[1],[...g,t[0]]);visit(t[2],[...g,-t[0]])}visit(defs.historicalTree,[]);assert(guards.length===2191,"leaf count");assert(new Set(guards.map(g=>g.slice().sort((a,b)=>a-b).join(","))).size===2191,"distinct leaves");
function check(clause,hints,formula=db){const a=new Set(clause.map(l=>-l));assert(a.size===clause.length&&[...a].every(l=>!a.has(-l)),"bad conclusion");for(let k=0;k<hints.length;k++){const id=hints[k],c=formula[id-1];assert(c&&id>0,"bad hint");assert(!c.some(l=>a.has(l)),"satisfied hint");const free=c.filter(l=>!a.has(-l));if(free.length===0){assert(k===hints.length-1,"early conflict");return true}assert(free.length===1,"nonunit");a.add(free[0])}throw Error("missing conflict")}
for(const row of [...v18.seed,...v18.rows]){assert(row.id===db.length+1,"V18 row id");check(row.clause,row.hints);db.push(row.clause)}
const originalOnlyEnd=db.length;
const basis=new Set([...prior.conditional_basis_ids,1846]);assert(basis.size===767,"prior count");
const geom=[];for(const r of minimized.records){let g=new Set(guards[r.terminal_id]);assert(r.guard.every(l=>g.has(l)),"geom mismatch "+r.terminal_id);assert(r.covered_ids.length===1&&r.covered_ids[0]===r.terminal_id,"geom singleton");geom.push({id:db.length+1,terminal:r.terminal_id,clause:r.guard.map(l=>-l),source:"W02 replayed geometric support"});db.push(geom.at(-1).clause);basis.add(r.terminal_id)}
assert(basis.size===867,"union count");
const unit=[];for(const r of units.records){let g=new Set(guards[r.terminal_id]);assert(r.premises.every(l=>g.has(l)),"unit mismatch");let c=r.premises.map(l=>-l);check(c,r.hints,db.slice(0,21602));unit.push({id:db.length+1,terminal:r.terminal_id,clause:c,hints:r.hints});db.push(c)}
const conditional=[];for(const terminal of [...basis].sort((a,b)=>a-b)){let clause=guards[terminal].map(l=>-l);conditional.push({id:db.length+1,terminal,clause});db.push(clause)}
const eight=[-262,-249,-230,-166,-191,-204,-205,-170];const eightId=db.length+1;db.push(eight);
let rounds=[],rows=[],derived=new Set(basis);
function runRound(){const occ=Array.from({length:557},()=>[]),idx=l=>l+278;for(let i=0;i<db.length;i++)for(const l of db[i]){assert(l!==0&&Math.abs(l)<=278,"literal");occ[idx(l)].push(i)}
const lens=Int16Array.from(db,c=>c.length);
function propagate(g){const a=new Int8Array(279),free=lens.slice(),sat=new Int16Array(db.length),q=[],hints=[];function assign(l){let v=Math.abs(l),s=l>0?1:-1;assert(a[v]===0,"duplicate assignment");a[v]=s;for(const i of occ[idx(l)]){free[i]--;sat[i]++}for(const i of occ[idx(-l)]){free[i]--;if(free[i]<=1&&sat[i]===0)q.push(i)}}
for(const l of g)assign(l);
for(let i=0;i<db.length;i++)if(free[i]<=1&&sat[i]===0)q.push(i);
for(let p=0;p<q.length;p++){let i=q[p];if(sat[i]||free[i]>1)continue;if(free[i]===0){hints.push(i+1);return hints}const l=db[i].find(l=>a[Math.abs(l)]===0);assert(l!==undefined,"free count");hints.push(i+1);assign(l)}return null}
let found=[],tested=0;for(let i=0;i<guards.length;i++){if(derived.has(i))continue;tested++;let h=propagate(guards[i]);if(h){const c=guards[i].map(l=>-l);check(c,h);found.push({terminal:i,clause:c,hints:h})}}rounds.push({tested,added:found.length});for(const r of found){r.id=db.length+1;db.push(r.clause);rows.push(r);derived.add(r.terminal)}return found.length}
while(runRound()){}
return {scope:"Conditional propagation, not SAT solver rerun: V18 independently replayed original-only tape, W02 independently replayed minimized geometric supports, W02 original unit rows independently replayed, prior exact candidate blockers, kernel-verified eight-clause. New rows strictly replayed against this explicit conditional database; no ordinary Lean verdict.",original_cnf_count:21602,original_only_end:originalOnlyEnd,geometric_supports:geom,unit_supports:unit,conditional_basis:conditional.map(({id,terminal})=>({id,terminal})),eight_id:eightId,eight_clause:eight,rounds,rows,distinct_before:867,distinct_after:derived.size,remaining:2191-derived.size,root_proved:false,kernel_verdict:null}
};
const paths=["inputs/formula.cnf","frontier/historical-cover/HistoricalCover.lean","verification/composition/v18-support-minimization.json","verification/composition/w02-minimized-geometric-cover.json","verification/w02-geometric-kernels/unit-replay-manifest.json","verification/composition/v9-cross-tape-corrected.json"];
const c=paths.map(p=>fs.readFileSync(path.join(process.argv[2],p),"utf8"));
console.log(JSON.stringify(prove(c[0],c[1],...c.slice(2).map(JSON.parse)),null,2));
