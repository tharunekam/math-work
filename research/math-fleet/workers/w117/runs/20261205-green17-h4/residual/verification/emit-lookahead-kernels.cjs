// Generate sparse source-bound ordinary Lean modules from the two verified RUP tapes.
const fs=require('node:fs'),path=require('node:path');
function emitLookahead(cnf,old,news,lean){
 const A=(v,m="invalid")=>{if(!v)throw Error(m)};
 const orig=cnf.trim().split("\n").slice(1).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1));A(orig.length===21602);
 const tape=[...old.steps,...news.steps],cut=orig.length;
 const geo=[];for(const [name,m,pol] of [["red",2,-1],["blue",16,1]])for(let d=1;d<=Math.floor(277/m);d++)for(let a=0;a<278-m*d;a++)geo.push([`.${name} ${d-1} ${a}`,Array.from({length:m+1},(_,t)=>pol*(a+t*d+1))]);
 for(let d=1;d<=139;d++)geo.push([`.pair ${d-1}`,[-(279-2*d),-(279-d)]]);
 geo.push([".end277",[-278]],[".end276",[-277]],[".witness",Array.from({length:15},(_,i)=>262+i)]);
 A(JSON.stringify(geo.map(r=>r[1]))===JSON.stringify(orig),"geometry mismatch");
 const trees={};for(const m of lean.matchAll(/(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)/g)){const toks=m[2].match(/\(|\)|\.split|\.leaf|part\d+|\d+/g);A(toks.join("")===m[2].replace(/\s/g,""));let pos=0;function parse(){let t=toks[pos++];if(t===".leaf")return null;if(t in trees)return trees[t];A(t==="("&&toks[pos++]===".split");let v=Number(toks[pos++])+1,y=parse(),n=parse();A(toks[pos++]===")");return [v,y,n];}trees[m[1]]=parse();A(pos===toks.length);}
 const guards=[];function walk(t,g){if(t===null){guards.push(g);return;}walk(t[1],[...g,t[0]]);walk(t[2],[...g,-t[0]]);}walk(trees.historicalTree,[]);A(guards.length===2191);
 const lit=x=>`(${Math.abs(x)-1}, ${x>0?"true":"false"})`,list=x=>"["+x.join(", ")+"]";
 function replay(db,steps){db=db.slice();for(const [c,h] of steps){const a=new Set(c.map(x=>-x));A(a.size===c.length&&!c.some(x=>a.has(x)));let done=false;for(let k=0;k<h.length;k++){const d=db[h[k]-1];A(d&&!d.some(x=>a.has(x)),"invalid hint");const left=d.filter(x=>!a.has(-x));if(!left.length){A(k===h.length-1);done=true;break;}A(left.length===1);a.add(left[0]);}A(done);db.push(c);}return db;}
 replay(orig,tape);
 function closure(idx){const seen=new Set(),base=new Set();function visit(h){if(h<=cut){base.add(h);return;}if(seen.has(h))return;A(h<=cut+tape.length);seen.add(h);for(const k of tape[h-cut-1][1]){A(k<h);visit(k);}}visit(idx);return {base:[...base].sort((a,b)=>a-b),steps:[...seen].sort((a,b)=>a-b)};}
 const rows=[];
 for(const id of news.newCovered){const g=guards[id],set=new Set(g);let best=null;for(let i=0;i<tape.length;i++){const c=tape[i][0];if(!c.every(x=>set.has(-x)))continue;const cl=closure(cut+i+1),cost=cl.base.length+cl.steps.reduce((s,h)=>s+tape[h-cut-1][1].length,0);if(!best||cost<best.cost)best={...cl,cost,idx:cut+i+1};}A(best,"no blocker");const c=tape[best.idx-cut-1][0],prem=c.map(x=>-x),base=best.base,map=new Map(base.map((h,i)=>[h,i+1]));let n=base.length+prem.length;const steps=best.steps.map(h=>{const [l,hs]=tape[h-cut-1];const tr=hs.map(k=>{A(map.has(k));return map.get(k)});map.set(h,++n);return [l,tr]});steps.push([[],[...prem.map((_,i)=>base.length+i+1),map.get(best.idx)]]);
 const input=[...base.map(h=>orig[h-1]),...prem.map(x=>[x])];replay(input,steps);A(steps.at(-1)[0].length===0);const origins=[...base.map(h=>geo[h-1][0]),...prem.map(x=>`.guard ${lit(x)}`)];
 const trace=list(steps.map(([c,h])=>`(${list(c.map(lit))}, ${list(h.map(String))})`));
 rows.push({id,guard:g,blocker:best.idx,base:base.length,prem:prem.length,steps:steps.length,hints:steps.reduce((s,r)=>s+r[1].length,0),lean:`  ⟨${list(g.slice().reverse().map(lit))}, ${list(origins)}, ${trace}⟩`});
 }
 const files={};for(let start=0;start<rows.length;start+=4){const n=String(start/4).padStart(2,"0"),ns=`Green17Bridge.Historical.Lookahead.Part${n}`;files[`LookaheadPart${n}.lean`]=`import HistoricalMultiCore\n\nnamespace ${ns}\nopen Green17Bridge.Sparse\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\ndef entries : List Multipath := [\n${rows.slice(start,start+4).map(r=>r.lean).join(",\n")}\n]\n\ntheorem provenance : entries.all Multipath.hasOrigins = true := by decide +kernel\ntheorem replays : entries.all Multipath.replays = true := by decide +kernel\n\ndef guards := entries.map Multipath.guard\n\ntheorem excludes : ∀ cube ∈ guards, ExcludesCube counterexampleCNF cube :=\n  exclude_multipath_group entries provenance replays\n\nend ${ns}\n\n#print axioms ${ns}.excludes\n`;}
 return {files,rows:rows.map(({lean,...r})=>r)};
}
const base=path.resolve(__dirname,'..'),out=process.argv[2];const r=emitLookahead(fs.readFileSync(path.join(base,'inputs/formula.cnf'),'utf8'),JSON.parse(fs.readFileSync(path.join(__dirname,'learned-cover-replay.json'),'utf8')),JSON.parse(fs.readFileSync(path.join(__dirname,'lookahead-cover.json'),'utf8')),fs.readFileSync(path.join(base,'frontier/historical-cover/HistoricalCover.lean'),'utf8'));fs.mkdirSync(out,{recursive:true});for(const [n,s] of Object.entries(r.files))fs.writeFileSync(path.join(out,n),s);console.log(JSON.stringify(r.rows));
