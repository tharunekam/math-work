'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const [formula,root,stage]=process.argv.slice(2);
const assert=(x,m)=>{if(!x)throw Error(m||'invariant')};
const hex=b=>crypto.createHash('sha256').update(b).digest('hex');
const git=b=>crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
const table=JSON.parse(fs.readFileSync(path.join(root,'pure-835/catalogue.json')));
function blob(f,expected){const b=fs.readFileSync(f);assert(git(b)===expected,'hash '+f);return b}
const base=blob(formula,table.original_blob),D=base.toString().trimEnd().split('\n').slice(1).map(s=>s.trim().split(/\s+/).map(Number).slice(0,-1));
assert(D.length===21602);const size=D.length;
const prior=['prior-learned.json','prior-lookahead.json','prior-multichoice.json'].flatMap((n,i)=>JSON.parse(blob(path.join(root,n),table.basis[i][0])).steps);
assert(prior.length===835);const add=table.segments.flatMap(s=>JSON.parse(blob(path.join(root,'pure-835',s.path),s.git)));
assert(add.length===2994);
const tape=[...prior,...add],db=D.slice(),geo=[];
for(const [name,m,pol] of [['red',2,-1],['blue',16,1]])for(let d=1;d<=Math.floor(277/m);d++)for(let a=0;a<278-m*d;a++){const row=Array.from({length:m+1},(_,k)=>pol*(a+d*k+1));assert(row.join()===D[geo.length].join());geo.push('(.geo (.'.concat(name,' ',d-1,' ',a,'))'))}
for(let j=1;j<=139;j++){assert(D[geo.length].join()===(-(279-2*j))+','+(-(279-j)));geo.push('(.geo (.pair '+(j-1)+'))')}
geo.push('(.geo .end277)','(.geo .end276)','(.geo .witness)');assert(geo.length===size);
let totalHints=0;
for(const [target,hints] of tape){const falsified=new Set(target);let done=false;
 for(let i=0;i<hints.length;i++){const row=db[hints[i]-1];assert(row&&!row.some(x=>falsified.has(-x)),'bad premise');const free=row.filter(x=>!falsified.has(x));if(free.length===0){assert(i===hints.length-1);done=true;break}assert(free.length===1,'not unit');falsified.add(-free[0])}
 assert(done,'missing conflict');db.push(target);totalHints+=hints.length
}
const slices=JSON.parse(fs.readFileSync(path.join(root,'pure-835/slices.json'))),heavy=slices.find(x=>x.id===2038);
assert(heavy.steps===2616&&heavy.hints===95480);
const needed=new Set(),todo=[heavy.blocker];
while(todo.length){const id=todo.pop();if(id<=size||needed.has(id))continue;needed.add(id);for(const ref of tape[id-size-1][1]){assert(ref<id);if(ref>size)todo.push(ref)}}
const order=[...needed].sort((a,b)=>a-b);
assert(order.length===heavy.steps-1);const modules=['KernelBridge','ResidualCases','SparseCore','CaseTree','HistoricalCover','HistoricalMultiCore','F6DerivedCore'];
const list=xs=>'['+xs.join(', ')+']';const lit=x=>'('+(Math.abs(x)-1)+', '+(x>0?'true':'false')+')';const disk=(name,code)=>fs.writeFileSync(path.join(stage,name+'.lean'),code);
const width=32;let last='F6DerivedCore',supportCount=0;
for(let start=0;start<order.length;start+=width){const part='F6RupBlock'+String(start/width).padStart(3,'0');
 const output=['import '+last,'namespace Green17Bridge.Historical.F6Derived','set_option maxRecDepth 100000','set_option maxHeartbeats 0',''];
 for(const id of order.slice(start,start+width)){const [goal,hints]=tape[id-size-1],support=[];const row=hints.map(h=>{if(h<=size)return geo[h-1];assert(needed.has(h));support.push('h'+h);return '(.learned c'+h+')'});supportCount+=support.length;
  output.push('def c'+id+' : Green17Bridge.RUP.Clause := '+list(goal.map(lit)),
   'private def rows'+id+' : List Source := '+list(row),
   'theorem h'+id+' : Holds c'+id+' := infer rows'+id+' c'+id+' (by decide +kernel) '+(support.length?'⟨'+support.concat('trivial').join(', ')+'⟩':'trivial'),'');
 }
 output.push('end Green17Bridge.Historical.F6Derived');disk(part,output.join('\n')+'\n');modules.push(part);last=part;
}
const small=slices.filter(x=>x.id!==2038);assert(small.length===4);
for(const r of small){const n='F6Exact'+r.id;fs.copyFileSync(path.join(root,'pure-835',n+'.lean'),path.join(stage,n+'.lean'));modules.push(n)}
const final='F6FiveCanonical';const out=[...small.map(x=>'import F6Exact'+x.id),'import '+last,'import HistoricalCover','namespace Green17Bridge.Historical.F6Five','set_option maxRecDepth 150000','set_option maxHeartbeats 0'];
for(const r of small)out.push('theorem exclude'+r.id+' : ExcludesCube counterexampleCNF ((historicalTree.guards [])['+r.id+']!) :=',
  '  F6Terminal'+r.id+'.excludes _ (by decide +kernel)','#print axioms exclude'+r.id,'');
out.push('theorem exclude2038 : ExcludesCube counterexampleCNF ((historicalTree.guards [])[2038]!) :=',
 '  F6Derived.exclude _ _ F6Derived.h'+heavy.blocker+' (by decide +kernel)','#print axioms exclude2038','end Green17Bridge.Historical.F6Five');
disk(final,out.join('\n')+'\n');modules.push(final);
const sources=Object.fromEntries(modules.map(n=>[n,hex(fs.readFileSync(path.join(stage,n+'.lean')))]));
const result={modules,sources,slices,heavy_steps:order.length,heavy_blocker:heavy.blocker,prior_dependency_occurrences:supportCount,replicated_835_and_2994:true,hints_replayed:totalHints,parts:Math.ceil(order.length/width)};
console.log(JSON.stringify(result));
