'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const [formula,certificate,destination]=process.argv.slice(2);
const hash=x=>crypto.createHash('sha256').update(x).digest('hex');
const git=b=>crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
const assert=(ok,m='invalid certificate')=>{if(!ok)throw Error(m)};
const fmt=xs=>'['+xs.join(',')+']',lit=v=>'('+(Math.abs(v)-1)+','+(v>0?'true':'false')+')';
const raw=fs.readFileSync(formula),doc=JSON.parse(fs.readFileSync(certificate));
assert(doc.steps.length===doc.step_count&&doc.targets.length>0&&Number.isInteger(doc.shard)&&git(raw)===doc.original_git&&hash(raw)===doc.original_sha256);
const db=raw.toString().trim().split('\n').slice(1).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1));
const n=db.length;assert(n===21602);
const geo=[];for(const [tag,m,sign] of [['red',2,-1],['blue',16,1]])for(let ds=1;ds<=Math.floor(277/m);ds++)for(let a=0;a<278-m*ds;a++){const r=Array.from({length:m+1},(_,k)=>sign*(a+k*ds+1));assert(r.join()===db[geo.length].join());geo.push('(.geo (.'+tag+' '+(ds-1)+' '+a+'))');}
for(let j=1;j<=139;j++){assert(db[geo.length].join()===(-(279-2*j))+','+(-(279-j)));geo.push('(.geo (.pair '+(j-1)+'))')}
for(const [tag,r] of [['end277',[-278]],['end276',[-277]],['witness',Array.from({length:15},(_,i)=>262+i)]]){assert(db[geo.length].join()===r.join());geo.push('(.geo .'+tag+')')}
assert(geo.length===n);
let hints=0;for(const [c,hs] of doc.steps){const f=new Set(c);assert(hs.length&&c.every(v=>!f.has(-v)));let closed=false;for(const [i,h] of hs.entries()){const row=db[h-1];assert(row&&row.every(x=>!f.has(-x)));const free=row.filter(x=>!f.has(x));if(!free.length){assert(i+1===hs.length);closed=true;break}assert(i+1<hs.length&&free.length===1);f.add(-free[0])}assert(closed);hints+=hs.length;db.push(c)}
assert(hints===doc.hints);
const shard='C100P'+String(doc.shard).padStart(2,'0'), prefix='Green17Bridge.Historical.F6Derived.'+shard;const mods=['KernelBridge','ResidualCases','SparseCore','CaseTree','HistoricalCover','F6DerivedCore'];let last='F6DerivedCore';
for(let i=0;i<doc.steps.length;i+=32){const part='F6'+shard+'Block'+String(i/32).padStart(3,'0'),lines=['import '+last,'namespace '+prefix,'set_option maxRecDepth 150000','set_option maxHeartbeats 0'];
 for(let j=i;j<Math.min(i+32,doc.steps.length);j++){const id=n+1+j,[c,hs]=doc.steps[j],s=[];const sources=hs.map(h=>{if(h<=n)return geo[h-1];assert(h<id);s.push('h'+h);return '(.learned c'+h+')'});lines.push('def c'+id+' : Green17Bridge.RUP.Clause := '+fmt(c.map(lit)),'private def rows'+id+' : List Source := '+fmt(sources),'theorem h'+id+' : Holds c'+id+' := infer rows'+id+' c'+id+' (by decide +kernel) '+(s.length?'⟨'+s.concat('trivial').join(',')+'⟩':'trivial'))}
 lines.push('end '+prefix);fs.writeFileSync(path.join(destination,part+'.lean'),lines.join('\n')+'\n');mods.push(part);last=part;
}
const final='F6'+shard+'Canonical',space='Green17Bridge.Historical.'+final,lines=['import '+last,'import HistoricalCover','namespace '+space,'open F6Derived.'+shard,'set_option maxRecDepth 180000','set_option maxHeartbeats 0'],decl=[];
for(const q of doc.targets){const i=q.canonical_id,l=q.proved_literal,guard='((historicalTree.guards [])['+i+']!)',fact='h'+q.clause_id;
 if(l===null){const nm='exclude'+i;lines.push('theorem '+nm+' : ExcludesCube counterexampleCNF '+guard+' :=','  F6Derived.exclude _ _ '+fact+' (by decide +kernel)','#print axioms '+nm);decl.push(nm)}
 else {const v=Math.abs(l)-1,good=l>0?'true':'false',bad=l>0?'false':'true',nm=(l>0?'red':'blue')+i+'Cell'+v,opp='opposite'+i+'Cell'+v;
  const absurd='exact False.elim ('+opp+' f hf (matchesCube_cons f '+v+' '+bad+' _ he hm))';
  lines.push('private theorem '+opp+' : ExcludesCube counterexampleCNF (('+v+','+bad+') :: '+guard+') :=','  F6Derived.exclude _ _ '+fact+' (by decide +kernel)','theorem '+nm+' (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) (hm : MatchesCube f '+guard+') : f '+v+' = '+good+' := by','  cases he : f '+v+' with','  | false => '+(good==='false'?'rfl':absurd),'  | true => '+(good==='true'?'rfl':absurd),'#print axioms '+nm);decl.push(nm)}
}
lines.push('end '+space);fs.writeFileSync(path.join(destination,final+'.lean'),lines.join('\n')+'\n');mods.push(final);
console.log(JSON.stringify({modules:mods,explicit_canonical_theorems:decl,final_module:final,hashes:Object.fromEntries(mods.map(n=>[n,hash(fs.readFileSync(path.join(destination,n+'.lean')))])),global_additions:doc.step_count,original_only_positive_hints:hints}));
