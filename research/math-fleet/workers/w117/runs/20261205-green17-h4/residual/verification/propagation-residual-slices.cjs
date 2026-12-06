// Bottom-up composition of existing original-CNF RUP blockers; no new solver or branching.
function joinCover(cnf,lean,tape,previous,archive) {
 const assert=(x,m="invalid")=>{if(!x)throw Error(m)};
 const db=cnf.trim().split("\n").slice(1).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1));
 const base=db.length;assert(base===21602);
 const occ=Array.from({length:557},()=>[]),units=[],keys=new Map(),out=[];
 const key=c=>c.slice().sort((a,b)=>a-b).join(",");
 function idx(i){for(const l of db[i])occ[l+278].push(i);if(db[i].length===1)units.push([db[i][0],i]);keys.set(key(db[i]),i+1);}
 for(let i=0;i<db.length;i++)idx(i);
 function replay(c,h){const a=new Set(c.map(l=>-l));assert(a.size===c.length&&!c.some(l=>a.has(l)));for(let j=0;j<h.length;j++){const d=db[h[j]-1];assert(d&&!d.some(l=>a.has(l)),"satisfied hint");const f=d.filter(l=>!a.has(-l));if(!f.length){assert(j===h.length-1);return;}assert(f.length===1,"nonunit hint");a.add(f[0]);}throw Error("missing conflict");}
 for(const [c,h] of tape){replay(c,h);db.push(c);idx(db.length-1);}
 const seed=db.length;
 function append(c,h){replay(c,h);if(keys.has(key(c)))return keys.get(key(c));out.push([c,h]);db.push(c);idx(db.length-1);return db.length;}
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
  trace(conflict);const c=[...used].map(x=>-x).sort((a,b)=>a-b);replay(c,h);return [c,h];
 }
 const baseline=[],proofs=new Map();for(let i=0;i<guards.length;i++){let p=prop(guards[i],seed);if(p){baseline.push(i);proofs.set(i,p);}}
 const joins=[],closed=[],rounds=[];const initial=new Set(baseline);
 // Bottom-up prefix proof composition, not failed-literal search:
 // use concrete RUP derivations for both existing children, then resolve their blockers.
 let counter=0,knownPrefixes=new Map();
 function join(t,g){
   if(t===null){let i=counter++,p=proofs.get(i);return p?append(...p):null;}
   const v=t[0],l=join(t[1],[...g,v]),r=join(t[2],[...g,-v]);
   if(l!==null&&db[l-1].every(x=>g.includes(-x)))return l;
   if(r!==null&&db[r-1].every(x=>g.includes(-x)))return r;
   if(l===null||r===null)return null;
   const a=db[l-1],b=db[r-1];assert(a.includes(-v)&&b.includes(v));
   const c=[...new Set([...a.filter(x=>x!==-v),...b.filter(x=>x!==v)])].sort((x,y)=>x-y);
   assert(c.every(x=>g.includes(-x)));
   const old=db.length,n=append(c,[l,r]);if(db.length>old)joins.push({prefix:g,clause:c,hints:[l,r],id:n});
   return n;
 }
 for(let round=0;round<8;round++){
   const start=db.length,jstart=joins.length;counter=0;const root=join(trees.historicalTree,[]);assert(counter===2191);
   let fresh=0;for(let i=0;i<guards.length;i++)if(!proofs.has(i)){let p=prop(guards[i],db.length);if(p){proofs.set(i,p);closed.push({id:i,guard:guards[i],proof:p});fresh++;}}
   rounds.push({round,joined:joins.length-jstart,newCovered:fresh,added:db.length-start,root:root!==null});
   if(!fresh)break;
 }
 const saved=db.slice();db.length=base;for(const [c,h] of [...tape,...out]){replay(c,h);db.push(c);}assert(saved.length===db.length);
 for(const r of closed){assert(r.proof[0].every(l=>r.guard.includes(-l)));replay(...r.proof);}
 const known=new Set([...previous,...archive]);
 return {base,seed:seed-base,baseline:baseline.length,baselineProofs:baseline.map(id=>({id,guard:guards[id],proof:proofs.get(id)})),rounds,joinedParents:joins.length,derived:out.length,newCovered:closed.map(r=>r.id),outsideKnown:closed.filter(r=>!known.has(r.id)).map(r=>r.id),joins,closed,steps:out};
}

function exactResidualSlices(cnf,lean,tape,prior,archive) {
 const A=(x,m="invalid")=>{if(!x)throw Error(m)};
 const orig=cnf.trim().split("\n").slice(1).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1)),cut=orig.length;
 A(cut===21602);
 const x=joinCover(cnf,lean,tape,prior,archive), covered=new Set(x.baselineProofs.map(q=>q.id));
 A(prior.every(id=>covered.has(id)),"prior not contained in propagation proof set");
 const geo=[];
 for(const [name,m,pol] of [["red",2,-1],["blue",16,1]])for(let d=1;d<=Math.floor(277/m);d++)for(let a=0;a<278-m*d;a++)geo.push([["."+name,d-1,a].join(" "),Array.from({length:m+1},(_,t)=>pol*(a+t*d+1))]);
 for(let d=1;d<=139;d++)geo.push([".pair "+(d-1),[-(279-2*d),-(279-d)]]);
 geo.push([".end277",[-278]],[".end276",[-277]],[".witness",Array.from({length:15},(_,i)=>262+i)]);
 A(JSON.stringify(geo.map(q=>q[1]))===JSON.stringify(orig),"geometry");
 function replay(db,steps){db=db.slice();for(const [c,h] of steps){const a=new Set(c.map(v=>-v));A(a.size===c.length&&!c.some(v=>a.has(v)));let done=false;for(let k=0;k<h.length;k++){const d=db[h[k]-1];A(d&&!d.some(v=>a.has(v)),"satisfied or absent hint");const left=d.filter(v=>!a.has(-v));if(!left.length){A(k===h.length-1);done=true;break;}A(left.length===1,"nonunit");a.add(left[0]);}A(done,"missing conflict");db.push(c);}return db;}
 replay(orig,tape);
 const remaining=x.baselineProofs.filter(q=>!prior.includes(q.id)),rows=[];
 for(const q of remaining){
  const [blocker,hints]=q.proof,guards=blocker.map(l=>-l);A(guards.every(l=>q.guard.includes(l)));
  const used=new Set(),steps=new Set();
  function visit(h){A(h>0&&h<=cut+tape.length);if(h<=cut){used.add(h);return;}if(steps.has(h))return;steps.add(h);for(const k of tape[h-cut-1][1]){A(k<h);visit(k);}}
  for(const h of hints)visit(h);
  const ids=[...used].sort((a,b)=>a-b),deps=[...steps].sort((a,b)=>a-b),mapping=new Map(ids.map((h,i)=>[h,i+1]));
  let next=ids.length+guards.length;
  const trace=deps.map(h=>{const [c,hs]=tape[h-cut-1];const rr=hs.map(k=>{A(mapping.has(k));return mapping.get(k)});mapping.set(h,++next);return [c,rr]});
  trace.push([blocker,hints.map(h=>{A(mapping.has(h));return mapping.get(h)})]);next++;
  trace.push([[],[...guards.map((_,i)=>ids.length+i+1),next]]);
  replay([...ids.map(h=>orig[h-1]),...guards.map(v=>[v])],trace);
  rows.push({id:q.id,guard:q.guard,baseIds:ids,guardPremises:guards,trace,originalBlocker:blocker,originStrings:[...ids.map(h=>geo[h-1][0]),...guards.map(l=>".guard ("+(Math.abs(l)-1)+", "+(l>0)+")")]});
 }
 return {baseline:covered.size,prior:prior.length,fresh:rows.map(q=>q.id),rows,steps:rows.reduce((s,q)=>s+q.trace.length,0),hints:rows.reduce((s,q)=>s+q.trace.reduce((t,z)=>t+z[1].length,0),0),remaining:2191-covered.size};
}
const fs=require('node:fs'),path=require('node:path');const root=path.resolve(__dirname,'..');const paths=["inputs/formula.cnf","frontier/historical-cover/HistoricalCover.lean","verification/learned-cover-replay.json","verification/lookahead-cover.json","verification/multichoice-lookahead.json","verification/twolevel-lookahead.json","verification/archive-guard-lift.json","verification/tree-join-compose.json","verification/deeper-five-guard-lift.json","verification/deeper-five-tree-join.json","verification/composition/parent-union-v3.json"];const vals=paths.map(p=>fs.readFileSync(path.join(root,p),'utf8'));const j=vals.slice(2).map(JSON.parse),tape=j.slice(0,8).flatMap(v=>v.steps),prior=[...new Set([...j[8].covered_ids,...j[6].source_bound_new_exact_guards])].sort((a,b)=>a-b);console.log(JSON.stringify(exactResidualSlices(vals[0],vals[1],tape,prior,j[4].archive_bound_terminal_ids)));
