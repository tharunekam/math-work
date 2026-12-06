// Lift already verified sparse local proof clauses to original CNF RUP consequences; no SAT search.
function liftCover(cnf,lean,tape,existing,modules){
 const assert=(x,m="invalid")=>{if(!x)throw Error(m)};
 const db=cnf.trim().split("\n").slice(1).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1));
 const base=db.length;assert(base===21602);
 const geo=new Map();let rows=[];
 for(const [name,m,p] of [["red",2,-1],["blue",16,1]])for(let d=1;d<=Math.floor(277/m);d++)for(let a=0;a<278-m*d;a++)rows.push([`.${name} ${d-1} ${a}`,Array.from({length:m+1},(_,t)=>p*(a+t*d+1))]);
 for(let d=1;d<140;d++)rows.push([`.pair ${d-1}`,[-(279-2*d),-(279-d)]]);
 rows.push([".end277",[-278]],[".end276",[-277]],[".witness",Array.from({length:15},(_,i)=>262+i)]);
 assert(rows.length===base);for(let i=0;i<base;i++){assert(rows[i][1].join(",")===db[i].join(","));geo.set(rows[i][0],i+1);}
 const occ=Array.from({length:557},()=>[]),units=[],keys=new Map(),out=[];
 const key=c=>c.slice().sort((a,b)=>a-b).join(",");
 function idx(i){for(const l of db[i])occ[l+278].push(i);if(db[i].length===1)units.push([db[i][0],i]);keys.set(key(db[i]),i+1);}
 for(let i=0;i<db.length;i++)idx(i);
 function replay(database,c,h){const a=new Set(c.map(l=>-l));assert(a.size===c.length&&!c.some(l=>a.has(l)));for(let j=0;j<h.length;j++){const d=database[h[j]-1];assert(d&&!d.some(l=>a.has(l)),"satisfied hint");const f=d.filter(l=>!a.has(-l));if(!f.length){assert(j===h.length-1);return;}assert(f.length===1,"nonunit hint");a.add(f[0]);}throw Error("missing conflict");}
 for(const [c,h] of tape){replay(db,c,h);db.push(c);idx(db.length-1);}
 const seed=db.length;
 function append(c,h){replay(db,c,h);if(keys.has(key(c)))return keys.get(key(c));out.push([c,h]);db.push(c);idx(db.length-1);return db.length;}
 const trees={};for(const m of lean.matchAll(/(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){const toks=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g);assert(toks.join("")===m[2].replace(/\s/g,""));let pos=0;function parse(){let t=toks[pos++];if(t===".leaf")return null;if(t in trees)return trees[t];assert(t==="("&&toks[pos++]===".split");let v=Number(toks[pos++])+1,y=parse(),n=parse();assert(toks[pos++]===")");return [v,y,n];}trees[m[1]]=parse();assert(pos===toks.length);}
 const guards=[];function walk(t,g){if(t===null){guards.push(g);return;}walk(t[1],[...g,t[0]]);walk(t[2],[...g,-t[0]]);}walk(trees.historicalTree,[]);assert(guards.length===2191&&new Set(guards.map(g=>g.join(","))).size===2191);
 function prop(g,limit){
  const a=new Int8Array(279),why=new Int32Array(279).fill(-2),q=[];let conflict=-1,head=0;
  function put(l,i){const v=Math.abs(l),s=l>0?1:-1;if(a[v]===s)return;if(a[v]===-s){conflict=i;return;}a[v]=s;why[v]=i;q.push(l);}
  for(const l of g){assert(!a[Math.abs(l)]);put(l,-1);}
  for(const [l,i] of units){if(i>=limit)break;put(l,i);if(conflict>=0)break;}
  while(conflict<0&&head<q.length){const l=q[head++];for(const i of occ[-l+278]){if(i>=limit)break;let free=0,last=0,sat=false;for(const x of db[i]){const v=a[Math.abs(x)]*(x>0?1:-1);if(v===1){sat=true;break;}if(v===0){free++;last=x;}}if(sat||free>1)continue;if(!free){conflict=i;break;}put(last,i);if(conflict>=0)break;}}
  if(conflict<0)return null;
  const used=new Set(),seen=new Set(),h=[];
  function trace(i,implied=0){if(seen.has(i))return;seen.add(i);for(const x of db[i])if(x!==implied){const v=Math.abs(x);assert(a[v]*(x>0?1:-1)===-1,"reason not false");const r=why[v];if(r===-1)used.add(-x);else{assert(r>=0);trace(r,-x);}}h.push(i+1);}
  trace(conflict);const c=[...used].map(x=>-x).sort((a,b)=>a-b);replay(db,c,h);return [c,h];
 }
 const baseline=[],open=[];for(let i=0;i<guards.length;i++){if(prop(guards[i],seed))baseline.push(i);else open.push(i);}
 const parseLits=s=>[...s.matchAll(/\((\d+), (true|false)\)/g)].map(m=>(Number(m[1])+1)*(m[2]==="true"?1:-1));
 const lifted=[],nontrivial=[];
 let inputSteps=0,skippedTautologies=0;
 for(const module of modules){
  const entries=[...module.matchAll(/⟨(\[[^\]]*\]), (\[[^\]]*\]), (\[.*\])⟩/g)];assert(entries.length===5);
  for(const e of entries){
   const g=parseLits(e[1]), local=[], support=[], global=[];
   for(const s of e[2].slice(1,-1).split(", ").reduce((a,x)=>{if(x.endsWith("true)")||x.endsWith("false)"))a[a.length-1]+=", "+x;else a.push(x);return a;},[])){
     if(s.startsWith(".guard ")){const [l]=parseLits(s);assert(g.includes(l));local.push([l]);support.push([l]);global.push(null);}
     else{const id=geo.get(s);assert(id,"unmapped "+s);local.push(db[id-1]);support.push([]);global.push(id);}
   }
   const steps=[...e[3].matchAll(/\(\[([^\]]*)\], \[([^\]]*)\]\)/g)].map(m=>[parseLits(m[1]),m[2]?m[2].split(", ").map(Number):[]]);
   assert(steps.length&&steps.at(-1)[0].length===0);
   const id=guards.findIndex(x=>key(x)===key(g));assert(id>=0);
   const start=out.length;let lastSupport=[];
   for(const [c,h] of steps){
     replay(local,c,h);inputSteps++;
     const dep=[...new Set(h.flatMap(j=>support[j-1]))];assert(dep.every(l=>g.includes(l)));
     const clause=[...new Set([...c,...dep.map(l=>-l)])].sort((x,y)=>x-y);
     let ix=null;
     if(clause.some(l=>clause.includes(-l))){skippedTautologies++;}
     else{
       const a=new Set(clause.map(l=>-l)),hints=[];
       let conflict=false;
       for(const j of h){const r=global[j-1];if(r===null)continue;const d=db[r-1];if(d.some(l=>a.has(l)))continue;const f=d.filter(l=>!a.has(-l));if(f.length===0){hints.push(r);conflict=true;break;}assert(f.length===1,"lifted hint not unit");a.add(f[0]);hints.push(r);}
       assert(conflict,"lifted proof failed");ix=append(clause,hints);
     }
     local.push(c);support.push(dep);global.push(ix);lastSupport=dep;
   }
   assert(lastSupport.length<=g.length);
   lifted.push({id,originalGuard:g.length,support:lastSupport.length,steps:steps.length,added:out.length-start});
   if(lastSupport.length<g.length)nontrivial.push({id,guard:g,support:lastSupport});
  }
 }
 const closed=[];for(const i of open){const proof=prop(guards[i],db.length);if(proof){append(...proof);closed.push({id:i,guard:guards[i],proof});}}
 const saved=db.slice();db.length=base;for(const [c,h] of [...tape,...out]){replay(db,c,h);db.push(c);}assert(saved.length===db.length);
 for(const r of closed){assert(r.proof[0].every(l=>r.guard.includes(-l)));replay(db,...r.proof);}
 const prev=new Set(existing);
 return {base,seed:seed-base,baseline:baseline.length,inputSteps,skippedTautologies,lifted,nontrivial,derived:out.length,newCovered:closed.map(r=>r.id),outsideAccepted:closed.filter(r=>!prev.has(r.id)).map(r=>r.id),closed,steps:out};
}
const fs=require('node:fs'),path=require('node:path');const base=path.resolve(__dirname,'..');const read=f=>JSON.parse(fs.readFileSync(path.join(base,f),'utf8'));const tape=['learned-cover-replay','lookahead-cover','multichoice-lookahead','twolevel-lookahead'].flatMap(f=>read('verification/'+f+'.json').steps);const modules=[0,1,2].map(i=>fs.readFileSync(path.join(base,'frontier/historical-cover/kernel/HistoricalMulti0'+i+'.lean'),'utf8'));console.log(JSON.stringify(liftCover(fs.readFileSync(path.join(base,'inputs/formula.cnf'),'utf8'),fs.readFileSync(path.join(base,'frontier/historical-cover/HistoricalCover.lean'),'utf8'),tape,read('verification/composition/accepted-union-v2.json').distinct_certified_terminal_ids,modules)));
