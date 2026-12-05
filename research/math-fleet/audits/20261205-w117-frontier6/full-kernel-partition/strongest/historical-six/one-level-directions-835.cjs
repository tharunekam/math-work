const fs = require('node:fs');
function lookahead(cnf,tape,lean) {
 const assert=(v,m="invalid")=>{if(!v)throw Error(m)};
 const db=cnf.trim().split("\n").slice(1).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1));
 assert(db.length===21602);
 const occ=Array.from({length:557},()=>[]),units=[],keys=new Set(),out=[];
 function index(i){for(const l of db[i])occ[l+278].push(i);if(db[i].length===1)units.push([db[i][0],i]);}
 for(let i=0;i<db.length;i++)index(i);
 function replay(c,h){const a=new Set(c.map(l=>-l));assert(a.size===c.length&&!c.some(l=>a.has(l)));for(let j=0;j<h.length;j++){const d=db[h[j]-1];assert(d&&!d.some(l=>a.has(l)),"satisfied hint");const f=d.filter(l=>!a.has(-l));if(!f.length){assert(j===h.length-1);return;}assert(f.length===1,"nonunit hint");a.add(f[0]);}throw Error("missing conflict");}
 function append(c,h,record){replay(c,h);const k=c.slice().sort((a,b)=>a-b).join(",");if(keys.has(k))return false;keys.add(k);db.push(c);index(db.length-1);if(record)out.push([c,h]);return true;}
 for(const [c,h] of tape.steps)assert(append(c,h,false),"duplicate seed");
 const seed=db.length;
 const trees={};for(const m of lean.matchAll(/(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){const toks=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g);assert(toks.join("")===m[2].replace(/\s/g,""));let pos=0;function parse(){let t=toks[pos++];if(t===".leaf")return null;if(t in trees)return trees[t];assert(t==="("&&toks[pos++]===".split");let v=Number(toks[pos++])+1,y=parse(),n=parse();assert(toks[pos++]===")");return [v,y,n];}trees[m[1]]=parse();assert(pos===toks.length);}
 const guards=[];function walk(t,g){if(t===null){guards.push(g);return;}walk(t[1],[...g,t[0]]);walk(t[2],[...g,-t[0]]);}walk(trees.historicalTree,[]);assert(guards.length===2191);
 function prop(g,limit){
  const a=new Int8Array(279),why=new Int32Array(279).fill(-2),q=[];let conflict=-1,head=0;
  function put(l,i){const v=Math.abs(l),s=l>0?1:-1;if(a[v]===s)return;if(a[v]===-s){conflict=i;return;}a[v]=s;why[v]=i;q.push(l);}
  for(const l of g){assert(!a[Math.abs(l)]);put(l,-1);}
  for(const [l,i] of units){if(i>=limit)break;put(l,i);if(conflict>=0)break;}
  while(conflict<0&&head<q.length){const l=q[head++];for(const i of occ[-l+278]){if(i>=limit)break;let free=0,last=0,sat=false;for(const x of db[i]){const v=a[Math.abs(x)]*(x>0?1:-1);if(v===1){sat=true;break;}if(v===0){free++;last=x;}}if(sat||free>1)continue;if(!free){conflict=i;break;}put(last,i);if(conflict>=0)break;}}
  if(conflict<0)return {a,n:q.length};
  const used=new Set(),seen=new Set(),h=[];
  function trace(i,implied=0){if(seen.has(i))return;seen.add(i);for(const x of db[i])if(x!==implied){const v=Math.abs(x);assert(a[v]*(x>0?1:-1)===-1,"reason not false");const r=why[v];if(r===-1)used.add(-x);else{assert(r>=0);trace(r,-x);}}h.push(i+1);}
  trace(conflict);const c=[...used].map(x=>-x).sort((a,b)=>a-b);replay(c,h);return {a,n:q.length,proof:[c,h]};
 }
 const ids=[1074,1075,1082,1085,2038],stats=[];
 for(const id of ids){ const guard=guards[id];let checks=0;const start=out.length;for(let round=0;round<8;round++){const r=prop(guard,db.length);if(r.proof){append(...r.proof,true);break}let changed=false;for(let v=1;v<=278;v++){if(r.a[v])continue;for(const l of [v,-v]){const got=prop([...guard,l],db.length);checks++;if(got.proof&&append(...got.proof,true))changed=true}}if(!changed)break;}const root=prop(guard,db.length);if(root.proof)append(...root.proof,true);stats.push({id,checks,added:out.length-start,closed:!!root.proof});}
 const full=db.slice();db.length=21602;for(const [c,h] of [...tape.steps,...out]){replay(c,h);db.push(c)}assert(db.length===full.length);
 return {seedClauses:seed-21602,stats,steps:out};
}

const [formula,prior,cover] = process.argv.slice(2);
console.log(JSON.stringify(lookahead(fs.readFileSync(formula,'utf8'), JSON.parse(fs.readFileSync(prior)), fs.readFileSync(cover,'utf8'))));
