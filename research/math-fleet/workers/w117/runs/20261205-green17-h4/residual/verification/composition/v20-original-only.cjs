// Usage: node v20-original-only.cjs <residual-directory> <terminal> [out-directory]
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const convert=function convert(cnf,tree,v18,rec,rows){
 const A=(x,m)=>{if(!x)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const orig=[null,...cnf.trim().split(/\r?\n/).slice(1).map(s=>{const a=s.trim().split(/\s+/).map(Number);A(a.pop()===0,"DIMACS");return a})],geo=[null];
 function origin(k,c){A(eq(orig[geo.length],c),"geometry mismatch "+geo.length);geo.push(k)}
 for(const [name,len,pol] of [["red",2,-1],["blue",16,1]])for(let d=1;d<=Math.floor(277/len);d++)for(let a=0;a<278-len*d;a++)origin("."+name+" "+(d-1)+" "+a,Array.from({length:len+1},(_,i)=>pol*(a+i*d+1)));
 for(let d=1;d<=139;d++)origin(".pair "+(d-1),[-(279-2*d),-(279-d)]);origin(".end277",[-278]);origin(".end276",[-277]);origin(".witness",Array.from({length:15},(_,i)=>262+i));A(orig.length===21603&&geo.length===orig.length,"CNF geometry");
 const defs={};for(const m of tree.matchAll(/(?:private )?def (part\d+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){let t=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g),i=0;A(t.join("")===m[2].replace(/\s/g,""),"tree syntax");function parse(){let x=t[i++];if(x===".leaf")return null;if(x in defs)return defs[x];A(x==="("&&t[i++]===".split","constructor");let v=Number(t[i++])+1,y=parse(),n=parse();A(t[i++]===")","close");return [v,y,n]}defs[m[1]]=parse();A(i===t.length,"suffix")}
 const guards=[];function visit(t,g){if(t===null){guards.push(g.slice().reverse());return}visit(t[1],[...g,t[0]]);visit(t[2],[...g,-t[0]])}visit(defs.historicalTree,[]);A(guards.length===2191&&eq(guards[rec.terminal],rec.guard),"exact signed leaf");
 const guard=rec.guard,neg=guard.map(x=>-x),guardMap=new Map(guard.map((x,i)=>[Math.abs(x),{lit:x,i}]));
 function check(D,c,h){let a=new Set(c.map(x=>-x));A(a.size===c.length&&[...a].every(x=>!a.has(-x)),"tautology");for(let j=0;j<h.length;j++){const d=D[h[j]];A(d&&!d.some(x=>a.has(x)),"satisfied hint "+h[j]);const f=d.filter(x=>!a.has(-x));if(!f.length){A(j+1===h.length,"early conflict");return}A(f.length===1,"nonunit "+h[j]);a.add(f[0])}throw Error("no contradiction")}
 const full=orig.slice(),seeds=new Map();for(const r of [...v18.seed,...v18.rows]){A(r.id===full.length,"V18 order");check(full,r.clause,r.hints);full.push(r.clause);seeds.set(r.id,r)}A(full.length===22417,"V18 end");
 const start=24431;A(rows.length===rec.retained_rows&&rec.status==="unsat","case shape");
 const needed=new Set(),original=new Set();function need(h){if(h<=21602){A(h>0,"zero hint");original.add(h);return}if(h>24431)return;A(seeds.has(h),"conditional base dependency "+h);if(needed.has(h))return;needed.add(h);for(const x of seeds.get(h).hints)need(x)}
 for(let i=0;i<rows.length;i++){const r=rows[i];A(r.id===start+i+1,"row order");A(eq(r.clause.slice(-guard.length),neg),"lifted guard suffix");for(const h of r.hints){A(h<r.id,"forward hint");need(h)}}
 A(eq(rows.at(-1).clause,neg),"exact final guard");const seedIds=[...needed].sort((a,b)=>a-b),origIds=[...original].sort((a,b)=>a-b);
 // Independent original-only replay: no inherited blocker, parent, geometric or eight-clause references.
 const D=orig.slice(),map=new Map();for(const id of seedIds){const r=seeds.get(id),hs=r.hints.map(h=>h<=21602?h:map.get(h));check(D,r.clause,hs);map.set(id,D.length);D.push(r.clause)}
 for(const r of rows){const hs=r.hints.map(h=>h<=21602?h:map.get(h));check(D,r.clause,hs);map.set(r.id,D.length);D.push(r.clause)}
 // Independent sparse original-plus-exact-guard replay. Local learned clauses omit the discharged guard tail.
 const S=[null,...origIds.map(i=>orig[i]),...guard.map(x=>[x])],sm=new Map(origIds.map((x,i)=>[x,i+1])),trace=[];
 for(const id of seedIds){const r=seeds.get(id),hs=r.hints.map(h=>sm.get(h));check(S,r.clause,hs);sm.set(id,S.length);S.push(r.clause);trace.push([r.clause,hs])}
 for(const r of rows){const c=r.clause.slice(0,-guard.length),a=new Set(c.map(x=>-x)),hs=[];A(c.every(x=>!guardMap.has(Math.abs(x))),"learned guard overlap");let conflict=false;
  for(const h of r.hints){const id=sm.get(h),d=S[id];A(d,"sparse map "+h);
   for(const l of d){const g=guardMap.get(Math.abs(l));if(g&&!a.has(g.lit)&&!a.has(-g.lit)){A(l===-g.lit,"guard satisfies local reason");hs.push(origIds.length+g.i+1);a.add(g.lit)}}
   A(!conflict&&!d.some(x=>a.has(x)),"local satisfied reason");const free=d.filter(x=>!a.has(-x));hs.push(id);if(!free.length){conflict=true;continue}A(free.length===1,"local nonunit");a.add(free[0]);
  }
  A(conflict,"missing local conflict");check(S,c,hs);sm.set(r.id,S.length);S.push(c);trace.push([c,hs])
 }
 A(trace.at(-1)[0].length===0,"empty sparse conclusion");
 const lit=x=>`(${Math.abs(x)-1}, ${x>0?"true":"false"})`,ls=x=>"["+Array.from(x).join(", ")+"]",origins=[...origIds.map(x=>geo[x]),...guard.map(x=>".guard "+lit(x))];
 const name="V20Terminal"+rec.terminal,source=`import HistoricalMultiCore

namespace Green17Bridge.Historical.${name}
open Green17Bridge.Sparse
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Multipath := [
  ⟨${ls(guard.map(lit))},
    ${ls(origins)},
    [
${trace.map(([c,h])=>"      ("+ls(c.map(lit))+", "+ls(h)+")").join(",\n")}
    ]⟩
]

theorem provenance : entries.all Multipath.hasOrigins = true := by decide +kernel
theorem replays : entries.all Multipath.replays = true := by decide +kernel
def guards := entries.map Multipath.guard
theorem excludes : ∀ cube ∈ guards, ExcludesCube counterexampleCNF cube :=
  exclude_multipath_group entries provenance replays
end Green17Bridge.Historical.${name}

#print axioms Green17Bridge.Historical.${name}.excludes
`;
 return {terminal:rec.terminal,guard,seed_rows:seedIds.length,seed_ids:seedIds,original_origins:origIds.length,original_origin_ids:origIds,learned_rows:rows.length,sparse_steps:trace.length,sparse_hints:trace.reduce((s,r)=>s+r[1].length,0),original_only_replay:true,sparse_exact_guard_replay:true,conditional_dependencies:[],source,name:name+".lean",source_bytes:source.length,kernel_verdict:null,root_proved:false}
};
const root=process.argv[2],terminal=Number(process.argv[3]),out=process.argv[4]||path.join(root,'verification/v20-kernels');const read=(p,sha)=>{const b=fs.readFileSync(path.join(root,p));if(sha&&crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==sha)throw Error('blob mismatch '+p);return b.toString('utf8')};const manifest=JSON.parse(read('verification/composition/v20-conditional-cdcl.json','dfcc3a8b0289fd8f22a3dbdaebe6dae057e98e48'));const rec=manifest.results.find(r=>r.terminal===terminal);if(!rec)throw Error('unknown terminal');const rows=[];for(const c of rec.chunks){const part=JSON.parse(read('verification/composition/'+c.name,c.blob));if(part.length!==c.count||rows.length!==c.first_row)throw Error('chunk mismatch');rows.push(...part)}const r=convert(read('inputs/formula.cnf',manifest.source_blobs['inputs/formula.cnf']),read('frontier/historical-cover/HistoricalCover.lean',manifest.source_blobs['frontier/historical-cover/HistoricalCover.lean']),JSON.parse(read('verification/composition/v18-support-minimization.json',manifest.source_blobs['verification/composition/v18-support-minimization.json'])),rec,rows);fs.mkdirSync(out,{recursive:true});const dest=path.join(out,r.name);if(fs.existsSync(dest)&&fs.readFileSync(dest,'utf8')!==r.source)throw Error('existing source differs');fs.writeFileSync(dest,r.source);const sha256=crypto.createHash('sha256').update(r.source).digest('hex');delete r.source;console.log(JSON.stringify({...r,source_sha256:sha256},null,2));
