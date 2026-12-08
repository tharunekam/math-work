// Usage: node v19-global-parent-composition.cjs <residual-directory>
const fs=require('fs'),path=require('path');
const work=function work(cnf,tree,v18,aug,inventory){
const assert=(x,m)=>{if(!x)throw Error(m)};
const db=cnf.trim().split(/\n/).slice(1).map(l=>{let a=l.trim().split(/\s+/).map(Number);assert(a.pop()===0,"dimacs");return a});assert(db.length===21602,"base");
const defs={};for(const m of tree.matchAll(/(?:private )?def (part\d+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){let t=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g),i=0;assert(t.join("")===m[2].replace(/\s/g,""),"syntax");function parse(){let x=t[i++];if(x===".leaf")return null;if(x in defs)return defs[x];assert(x==="("&&t[i++]===".split","constructor");let v=Number(t[i++])+1,y=parse(),n=parse();assert(t[i++]===")","close");return [v,y,n]}defs[m[1]]=parse();assert(i===t.length,"suffix")}
const guards=[];function visit(t,g){if(t===null){guards.push(g.slice().reverse());return}visit(t[1],[...g,t[0]]);visit(t[2],[...g,-t[0]])}visit(defs.historicalTree,[]);assert(guards.length===2191,"tree size");
const original=db.slice();
function check(db,c,h){let a=new Set(c.map(x=>-x));assert(a.size===c.length&&[...a].every(x=>!a.has(-x)),"contradictory conclusion");for(let i=0;i<h.length;i++){const r=db[h[i]-1];assert(r&&h[i]>0&&!r.some(x=>a.has(x)),"bad hint "+h[i]);let u=r.filter(x=>!a.has(-x));if(!u.length){assert(i+1===h.length,"early conflict");return}assert(u.length===1,"nonunit");a.add(u[0])}throw Error("missing contradiction")}
for(const r of [...v18.seed,...v18.rows]){assert(r.id===db.length+1,"seed id");check(db,r.clause,r.hints);db.push(r.clause)}
const originalEnd=db.length;
for(const r of aug.geometric_supports){assert(r.id===db.length+1&&r.clause.every(x=>guards[r.terminal].includes(-x)),"geometric guard");db.push(r.clause)}
for(const r of aug.unit_supports){assert(r.id===db.length+1&&r.clause.every(x=>guards[r.terminal].includes(-x)),"unit guard");check(original,r.clause,r.hints);db.push(r.clause)}
const known=new Set(inventory.union_ids),ids=new Map(),basis=[];assert(known.size===1061,"basis");
for(const i of [...known].sort((a,b)=>a-b)){const id=db.length+1;db.push(guards[i].map(x=>-x));ids.set(i,id);basis.push({terminal:i,id})}
const eight=aug.eight_clause,eightId=db.length+1;db.push(eight);
const baseEnd=db.length,rows=[],joins=[],prefixCache=new Map();
function add(c,h,extra){check(db,c,h);let r={id:db.length+1,clause:c,hints:h,...extra};db.push(c);rows.push(r);return r.id}
function collapse(){let count=0,leaf=0;function go(t,path){if(t===null){const i=leaf++;return ids.get(i)||0}let a=go(t[1],[...path,t[0]]),b=go(t[2],[...path,-t[0]]);if(!a||!b)return 0;let k=path.join(",");if(prefixCache.has(k))return prefixCache.get(k);let c=path.map(x=>-x),id=add(c,[a,b],{kind:"parent",prefix:path});prefixCache.set(k,id);joins.push(id);count++;return id}let root=go(defs.historicalTree,[]);assert(leaf===2191,"tree traversal");return {count,root}}
const rounds=[];let j=collapse();
function propagationEngine(){const occ=Array.from({length:557},()=>[]);for(let i=0;i<db.length;i++)for(let l of db[i])occ[l+278].push(i);const lens=Int16Array.from(db,c=>c.length);
return function(g){const a=new Int8Array(279),free=lens.slice(),sat=new Int16Array(db.length),q=[],hints=[];function assign(l){let v=Math.abs(l);assert(!a[v],"duplicate assignment");a[v]=l>0?1:-1;for(const i of occ[l+278]){free[i]--;sat[i]++}for(const i of occ[278-l]){free[i]--;if(free[i]<=1&&!sat[i])q.push(i)}}for(const l of g)assign(l);for(let i=0;i<db.length;i++)if(free[i]<=1&&!sat[i])q.push(i);for(let k=0;k<q.length;k++){const i=q[k];if(sat[i]||free[i]>1)continue;hints.push(i+1);if(!free[i])return hints;let l=db[i].find(l=>!a[Math.abs(l)]);assert(l!==undefined,"free mismatch");assign(l)}return null}
}
let newly=[];while(!j.root){let prop=propagationEngine(),newRows=[],tested=0;for(let i=0;i<guards.length;i++)if(!known.has(i)){tested++;let h=prop(guards[i]);if(h)newRows.push({terminal:i,h})}for(let r of newRows){let id=add(guards[r.terminal].map(x=>-x),r.h,{kind:"terminal",terminal:r.terminal});known.add(r.terminal);ids.set(r.terminal,id);newly.push(r.terminal)}rounds.push({tested,added:newRows.length,joined_before:j.count});if(!newRows.length)break;j=collapse()}
const replay=db.slice(0,baseEnd);for(let r of rows){assert(r.id===replay.length+1,"second replay id");check(replay,r.clause,r.hints);replay.push(r.clause)}
return {scope:"Conditional RUP composition using the exact reconciled 1061-source candidate inventory, original-only V18 seed, inherited geometric supports, original unit supports, and accepted eight-clause. Parent joins and new terminal exclusions independently strictly replayed twice. No solver rerun; no unconditional or kernel verdict for the full basis.",original_count:original.length,original_only_end:originalEnd,geometric_supports:aug.geometric_supports,unit_supports:aug.unit_supports,basis,eight,eightId,baseEnd,rounds,joins:joins.length,rows,added_terminals:newly,union_before:1061,union_after:known.size,remaining:2191-known.size,root_conditional:!!j.root,root_proved:false,kernel_verdict:null}};
const paths=["inputs/formula.cnf","frontier/historical-cover/HistoricalCover.lean","verification/composition/v18-support-minimization.json","verification/composition/w02-augmented-propagation.json","verification/composition/global-reconciled-inventory-v19.json"];
const raw=paths.map(p=>fs.readFileSync(path.join(process.argv[2],p),'utf8'));
console.log(JSON.stringify(work(raw[0],raw[1],...raw.slice(2).map(JSON.parse)),null,2));
