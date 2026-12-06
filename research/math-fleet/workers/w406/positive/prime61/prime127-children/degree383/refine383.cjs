'use strict';
const fs=require('node:fs'),path=require('node:path');
const [folder,source,mathFolder,planFile,beginRaw,endRaw,boundRaw,output]=process.argv.slice(2);
const dir=path.resolve(folder);
const {DegreeReader}=require(path.join(dir,'47-degree-replay.cjs'));
const {check}=require(path.join(dir,'high47.cjs'));
const arithmetic=require(path.resolve(mathFolder,'zero/direct/verify_847.cjs')).arithmetic(fs.readFileSync(source,'utf8'));
const plan=JSON.parse(fs.readFileSync(planFile)), bound=Number(boundRaw);
const get=n=>fs.readFileSync(path.join(dir,n),'utf8'), reader=new DegreeReader(get('47-degree-v2.lean'),JSON.parse(get('47-degree-v2-cursors.json')));
const groups=[],gstats=[];
const key=(level,b,D,xs)=>[level,b,D,...xs].join('/');
const same=(x,y)=>x.join('/')===y.join('/');
function reset(p){[reader.bit,reader.byte,reader.index,reader.next]=p}
for(let id=Number(beginRaw);id<Math.min(plan.groups.length,Number(endRaw));id++){
 const root=plan.groups[id], ext=new Map(root.deps.map(i=>{const g=plan.groups[i];return [key(g.level,g.b,g.D,g.X),[i,g]]}));
 const locals=[],used=[];let size=0,priced=0,term=0,edges=0;
 function visit(level,b,D,xs,prior){
  const before=reader.position(),k=key(level,b,D,xs);
  if(ext.has(k)){
   const [i,g]=ext.get(k);if(!same(g.before,before)||Number(prior)!==Number(g.prior)||used.includes(i))throw Error('bad original boundary '+id+'/'+i);
   used.push(i);reset(g.after);return {count:0,deps:[{old:i}]}
  }
  size++;
  const X=xs.map(String).map(n=>Number.isSafeInteger(Number(n))?Number(n):n).sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
  const st={level,b,c:0,D:String(D),X},w=reader.step(st,prior),children=[];
  if(!check(st,w))throw Error('original price rejected');
  if(w.terminal){term++;if(D<6n*xs.reduce((p,x)=>p*x,1n))throw Error('false terminal');}
  else {
   priced++;
   const costs=new Map(X.map((x,i)=>[String(x),BigInt(w.costs[i])]));
   const bad=arithmetic.price(BigInt(b),D,xs,BigInt(w.z),BigInt(w.H),BigInt(w.scale),xs.map(f=>costs.get(String(f))));
   if(bad)throw Error('Lean arithmetic rejected '+bad);
   const expected=arithmetic.successor(BigInt(b),D,xs,BigInt(w.z)).sort((a,b)=>a[0]<b[0]?-1:1);
   if(expected.length!==w.children.length)throw Error('arity');
   for(let i=0;i<expected.length;i++){
    const [v,d,fx]=expected[i],v0=w.children[i];
    if(String(v)!==String(v0.b)||String(d)!==v0.D||!same(fx.map(String).sort(),v0.X.map(String).sort())||v0.c!==0||v0.level!==level-1)throw Error('child mismatch');
    children.push(visit(level-1,v0.b,d,fx,w.z));edges++;
   }
  }
  let count=1+children.reduce((n,c)=>n+c.count,0);
  while(count>bound){
   let j=children.reduce((best,c,i)=>children[best].count<c.count?i:best,0);const split=children[j];
   if(split.count<=0)throw Error('partition stalled');
   children[j]={count:0,deps:[{local:locals.length}]};locals.push(split);count-=split.count;
  }
  return {level,b,D:String(D),c:0,X:xs.map(String),prior,before,after:reader.position(),count,deps:children.flatMap(c=>c.deps)};
 }
 reset(root.before);locals.push(visit(root.level,root.b,BigInt(root.D),root.X.map(BigInt),root.prior));
 if(!same(reader.position(),root.after)||used.length!==ext.size||size>128||size!==locals.reduce((n,v)=>n+v.count,0))throw Error('incomplete group '+id);
 groups.push({id,locals});gstats.push({size,priced,term,edges});
}
const total=Object.fromEntries(['size','priced','term','edges'].map(k=>[k,gstats.reduce((n,g)=>n+g[k],0)]));
fs.writeFileSync(output,JSON.stringify({groups,total,metrics:arithmetic.metrics})+'\n');console.log(JSON.stringify(total));
