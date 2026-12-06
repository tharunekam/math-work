/* Run from residual directory: node verification/composition/v14-archive-discharge.cjs */
const fs=require('node:fs');
const paths=["inputs/formula.cnf","frontier/historical-cover/HistoricalCover.lean","frontier/historical-cover/original-clause-exclusions.json","verification/archive-beyond-kernels/replay-manifest.json","verification/composition/v9-cross-tape-corrected.json","verification/composition/v9-failed-literal-first240.json","verification/archive-beyond-kernels/ArchiveBeyond19.lean","verification/archive-beyond-kernels/ArchiveBeyond20.lean","verification/archive-beyond-kernels/ArchiveBeyond21.lean","verification/archive-beyond-kernels/ArchiveBeyond22.lean","verification/archive-beyond-kernels/ArchiveBeyond23.lean","verification/archive-beyond-kernels/ArchiveBeyond24.lean","verification/archive-beyond-kernels/ArchiveBeyond25.lean","verification/archive-beyond-kernels/ArchiveBeyond26.lean","verification/archive-beyond-kernels/ArchiveBeyond27.lean","verification/archive-beyond-kernels/ArchiveBeyond28.lean"];
function lift(data,paths){
const A=(x,m)=>{if(!x)throw Error(m)},J=i=>JSON.parse(data[paths[i]]);
const db=[null,...data[paths[0]].trim().split(/\r?\n/).slice(1).map(x=>x.trim().split(/\s+/).map(Number).slice(0,-1))];A(db.length===21603,"cnf");
const geo=new Map();let pos=1;function origin(k,c){A(JSON.stringify(db[pos])===JSON.stringify(c),"geometry "+pos);geo.set(k,pos++)}
for(const [name,len,pol] of [["red",2,-1],["blue",16,1]])for(let d=1;d<=Math.floor(277/len);d++)for(let a=0;a<278-len*d;a++)origin("."+name+" "+(d-1)+" "+a,Array.from({length:len+1},(_,i)=>pol*(a+i*d+1)));
for(let d=1;d<=139;d++)origin(".pair "+(d-1),[-(279-2*d),-(279-d)]);origin(".end277",[-278]);origin(".end276",[-277]);origin(".witness",Array.from({length:15},(_,i)=>262+i));A(pos===21603,"geometry end");
const tree={};for(const m of data[paths[1]].matchAll(/(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){let ts=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g),k=0;A(ts.join("")===m[2].replace(/\s/g,""),"syntax");function parse(){let t=ts[k++];if(t===".leaf")return null;if(t in tree)return tree[t];A(t==="("&&ts[k++]===".split","split");let v=Number(ts[k++])+1,y=parse(),n=parse();A(ts[k++]===")","close");return[v,y,n]}tree[m[1]]=parse();A(k===ts.length,"trailing")}
const guards=[];function walk(t,g){if(!t){guards.push(g.slice().reverse());return}walk(t[1],[...g,t[0]]);walk(t[2],[...g,-t[0]])}walk(tree.historicalTree,[]);A(guards.length===2191,"tree count");const key=g=>g.slice().sort((a,b)=>a-b).join(",");A(new Set(guards.map(key)).size===2191,"unique");
function chk(D,c,hs){let as=new Set(c.map(x=>-x));A(as.size===c.length&&!c.some(x=>as.has(x)),"bad clause");for(let j=0;j<hs.length;j++){let d=D[hs[j]];A(d,"hint range "+hs[j]);A(!d.some(x=>as.has(x)),"satisfied");let f=d.filter(x=>!as.has(-x));if(!f.length){A(j===hs.length-1,"early");return}A(f.length===1,"not unit");as.add(f[0])}throw Error("no conflict")}
const rows=[],dedup=new Map();function add(c,h,meta){chk(db,c,h);let k=key(c);if(dedup.has(k))return dedup.get(k);db.push(c);let id=db.length-1;dedup.set(k,id);rows.push({clause_id:id,clause:c,hints:h,...meta});return id}
const direct=J(2);A(direct.length===432,"direct count");for(const r of direct){A(r.steps.length===1&&key(r.clause)===key(r.steps[0][0])&&r.clause.every(x=>r.guard.includes(-x)),"direct binding");add(r.clause,r.steps[0][1],{kind:"direct"})}
const directCount=rows.length;
const manifest=J(3),records=[];const lit=s=>[...s.matchAll(/\((\d+), (true|false)\)/g)].map(m=>(Number(m[1])+1)*(m[2]==="true"?1:-1));
for(let pi=6;pi<paths.length;pi++){
const name=paths[pi].split("/").at(-1),mod=manifest.modules.find(x=>x.name===name);A(mod,"module missing");
const src=data[paths[pi]],entries=[...src.matchAll(/⟨(\[.*?\]), (\[.*?\]), (\[.*?\])⟩/g)];A(entries.length===mod.ids.length,"entries "+name+" "+entries.length);
for(let ei=0;ei<entries.length;ei++){const id=mod.ids[ei],m=entries[ei],g=lit(m[1]);A(key(g)===key(guards[id]),"guard "+id);
const local=[null],mapping=[null],supports=[null];for(const s of m[2].slice(1,-1).split(", ").reduce((acc,x)=>{if(x.endsWith("true)")||x.endsWith("false)")){acc[acc.length-1]+=", "+x}else acc.push(x);return acc},[])){if(s.startsWith(".guard ")){let a=lit(s);A(a.length===1&&g.includes(a[0]),"guard origin");local.push(a);mapping.push(0);supports.push(a)}else{const ix=geo.get(s);A(ix,"origin "+s);local.push(db[ix]);mapping.push(ix);supports.push([])}}
const steps=[...m[3].matchAll(/\((\[(?:\([0-9]+, (?:true|false)\)(?:, )?)*\]), (\[(?:[0-9]+(?:, )?)*\])\)/g)].map(x=>[lit(x[1]),JSON.parse(x[2])]);const rec=manifest.records.find(x=>x.id===id);A(steps.length===rec.steps,"step count "+id+" "+steps.length);A(steps.reduce((a,x)=>a+x[1].length,0)===rec.hints,"hint count");A(steps.at(-1)[0].length===0,"no empty");
let skipped=0,actual=0;const start=rows.length;
for(const [c,hs] of steps){chk(local,c,hs);const support=[...new Set(hs.flatMap(h=>supports[h]))];A(support.every(x=>g.includes(x)),"support");const lc=[...new Set([...c,...support.map(x=>-x)])];let li=0;
if(lc.some(x=>lc.includes(-x))){skipped++}else{
let as=new Set(lc.map(x=>-x)),out=[],done=false;for(const h of hs){const ix=mapping[h];if(!ix)continue;const d=db[ix];if(d.some(x=>as.has(x)))continue;const free=d.filter(x=>!as.has(-x));A(free.length<=1,"lift nonunit "+id+" "+h);out.push(ix);if(!free.length){done=true;break}as.add(free[0])}
A(done,"lift no conflict "+id);li=add(lc,out,{kind:"lift",terminal_id:id,local_step:local.length,assumptions:support.length});actual++}
local.push(c);mapping.push(li);supports.push(support)}
const last=mapping.at(-1);A(last&&db[last].every(x=>g.includes(-x)),"final blocker");records.push({id,module:name,local_steps:steps.length,lifted:actual,tautological:skipped,new_rows:rows.length-start,guard_length:g.length,blocker:db[last],blocker_clause:last})}
}
const replay=[null,...db.slice(1,21603)];for(const r of rows){A(r.clause_id===replay.length,'sequence');chk(replay,r.clause,r.hints);replay.push(r.clause)}
const covered=new Set([...J(4).conditional_basis_ids,...J(5).closed_ids]);A(covered.size===767,"prior");
const occ=Array.from({length:557},()=>[]),lens=[0],units=[];for(let i=1;i<db.length;i++){let c=db[i];lens.push(c.length);if(c.length<=1)units.push(i);for(let l of c)occ[l+278].push(i)}
function prop(g){let a=new Int8Array(279),cnt=Uint16Array.from(lens),sat=new Uint8Array(db.length),q=units.slice(),hs=[];function assign(l){let v=Math.abs(l);A(!a[v],"repeat");a[v]=Math.sign(l);for(let i of occ[l+278])sat[i]=1;for(let i of occ[-l+278])if(!sat[i]&&--cnt[i]<=1)q.push(i)}for(let l of g)assign(l);for(let k=0;k<q.length;k++){let i=q[k];if(sat[i])continue;if(!cnt[i])return [...hs,i];if(cnt[i]!==1)continue;let l=db[i].find(x=>!a[Math.abs(x)]);A(l,"unit");hs.push(i);assign(l)}return null}
const new_ids=[];for(let i=0;i<guards.length;i++)if(!covered.has(i)){let h=prop(guards[i]);if(h){const c=guards[i].map(x=>-x);chk(db,c,h);new_ids.push(i)}}
return {scope:"Independent original-CNF assumption discharge of already published sparse archive certificates; no SAT search. Direct RUP blockers included. Sparse local and unconditional replay checked; no conditional candidate basis used in propagation.",direct_unique:directCount,records,rows,new_ids,prior_count:covered.size,candidate_union:covered.size+new_ids.length,remaining:2191-covered.size-new_ids.length,kernel_verdict:null,root_proved:false};
}
const data=Object.fromEntries(paths.map(p=>[p,fs.readFileSync(p,'utf8')]));console.log(JSON.stringify(lift(data,paths)));
