// Original-formula RUP propagation with generalized historical blockers.
// Run: node learned-cover-replay.cjs
const fs=require('node:fs'),path=require('node:path');
function replayCover(cnfText,lean,rows) {
 const assert=(v,m="invalid")=>{if(!v)throw Error(m)};
 const db=cnfText.trim().split("\n").slice(1).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1));
 const original=db.length;assert(original===21602&&rows.length===432);
 const code=x=>x+278;
 const occ=Array.from({length:557},()=>[]);
 const units=[];
 function addIndex(i){for(const l of db[i])occ[code(l)].push(i);if(db[i].length===1)units.push([db[i][0],i]);}
 for(let i=0;i<db.length;i++)addIndex(i);
 const steps=[];
 function check(c,h){
  let a=new Set(c.map(x=>-x));assert(a.size===c.length&&!c.some(x=>c.includes(-x)));
  for(let j=0;j<h.length;j++){let r=db[h[j]-1];assert(r&&!r.some(x=>a.has(x)),"bad hint");let f=r.filter(x=>!a.has(-x));if(!f.length){assert(j===h.length-1);return;}assert(f.length===1);a.add(f[0]);}
  throw Error("no conflict");
 }
 const keys=new Map();
 function append(c,h){check(c,h);let key=c.slice().sort((a,b)=>a-b).join(",");if(keys.has(key))return keys.get(key);let i=db.length;db.push(c);addIndex(i);steps.push([c,h]);keys.set(key,i);return i;}
 for(const r of rows){assert(r.clause.every(x=>r.guard.includes(-x)));append(...r.steps[0]);}
 const seedEnd=db.length;
 const trees={};for(const m of lean.matchAll(/(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){const toks=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g);assert(toks.join("")===m[2].replace(/\s/g,""));let pos=0;function parse(){let t=toks[pos++];if(t===".leaf")return null;if(t in trees)return trees[t];assert(t==="("&&toks[pos++]===".split");let v=Number(toks[pos++])+1,y=parse(),n=parse();assert(toks[pos++]===")");return [v,y,n];}trees[m[1]]=parse();assert(pos===toks.length);}
 const guards=[];function walk(t,g){if(t===null){guards.push(g);return;}walk(t[1],[...g,t[0]]);walk(t[2],[...g,-t[0]]);}walk(trees.historicalTree,[]);assert(guards.length===2191);
 // Reason-carrying occurrence propagation; limit excludes learned clauses for baseline.
 function propagate(g,limit){
  let a=new Int8Array(279),reason=new Int32Array(279).fill(-2),queue=[],head=0, conflict=-1;
  function put(l,i){let v=Math.abs(l),sg=l>0?1:-1;if(a[v]===sg)return;if(a[v]===-sg){conflict=i;return;}a[v]=sg;reason[v]=i;queue.push(l);}
  for(let l of g){assert(a[Math.abs(l)]===0);put(l,-1);}
  for(let [l,i] of units){if(i>=limit)break;put(l,i);if(conflict>=0)break;}
  while(conflict<0&&head<queue.length){let l=queue[head++];for(let i of occ[code(-l)]){if(i>=limit)break;let c=db[i],free=0,last=0,sat=false;for(let x of c){let v=a[Math.abs(x)]*(x>0?1:-1);if(v===1){sat=true;break;}if(v===0){free++;last=x;}}if(sat||free>1)continue;if(free===0){conflict=i;break;}put(last,i);if(conflict>=0)break;}}
  if(conflict<0)return null;
  // Reverse reason graph; topological DFS gives a RUP hint sequence from only used assumptions.
  const used=new Set(),seen=new Set(),h=[];
  function trace(i,implied=0){if(seen.has(i))return;seen.add(i);for(let x of db[i])if(x!==implied){let v=Math.abs(x);assert(a[v]*(x>0?1:-1)===-1,"reason not false");let r=reason[v];if(r===-1)used.add(-x);else{assert(r>=0);trace(r,-x);}}h.push(i+1);}
  trace(conflict);
  let c=[...used].map(x=>-x).sort((a,b)=>a-b);check(c,h);return [c,h];
 }
 const direct=guards.map(g=>propagate(g,original)!==null);
 let known=new Map(),round=0;
 while(true){let added=0;for(let i=0;i<guards.length;i++){if(known.has(i))continue;let r=propagate(guards[i],db.length);if(!r)continue;let old=db.length,idx=append(...r);if(db.length>old)added++;known.set(i,{terminal:i,guard:guards[i],clauseIndex:idx+1,baseline:direct[i]});}
 round++;if(!added||round>=8)break;}
 let covered=[...known.values()].sort((a,b)=>a.terminal-b.terminal);
 for(let r of covered)assert(db[r.clauseIndex-1].every(x=>r.guard.includes(-x)));
 return {original,seedClauses:seedEnd-original,terminalCount:guards.length,baseline:direct.filter(Boolean).length,closed:covered.length,additional:covered.filter(x=>!x.baseline).length,rounds:round,derived:db.length-seedEnd,steps,covered};
}
const base=path.resolve(__dirname,'..','frontier','historical-cover');
console.log(JSON.stringify(replayCover(fs.readFileSync(path.join(base,'../../inputs/formula.cnf'),'utf8'),fs.readFileSync(path.join(base,'HistoricalCover.lean'),'utf8'),JSON.parse(fs.readFileSync(path.join(base,'original-clause-exclusions.json'),'utf8')))));
