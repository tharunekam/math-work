'use strict';
function chartSources(F,C,generate){
 const trees=new Map();
 const packet=generate(F,C,row=>{
   const t=trees.get(row.tri)||{initial:null,steps:new Map()};trees.set(row.tri,t);
   if('initial' in row){if(t.initial)throw Error('duplicate anchor');t.initial=row;}
   else{const key=[row.level,row.prefix,row.h].join(',');if(t.steps.has(key))throw Error('duplicate physical prefix');t.steps.set(key,row);}
 });
 const get=(a,k)=>{if(!a.has(k))throw Error('missing certificate '+k);return a.get(k)};
 const pool=packet.pool,clean=new Map(packet.simplifications.map(a=>[a.raw,a])),
   join=new Map(packet.bezouts.map(b=>[[b.a,b.b].sort((x,y)=>x-y).join(','),b])),
   list=(a,f=String)=>'['+a.map(f).join(',')+']',lpoly=i=>list(pool[i]),one=pool.findIndex(p=>p.join(',')==='1'),
   ix=String(F.idx).padStart(4,'0'),f='Erdos132.ConicGram.Cases.f'+ix,c='Erdos132.ConicGram.Cases.c'+ix;
 const allStars=new Map(packet.stars.map(w=>[w.word,w.p])),claimed=new Set(),out=[];
 const other=[0,1,2,3,4,5,6].filter(n=>!F.triangle.includes(n));
 for(const [tri,data] of trees){
   const rowDefs=new Map(),gcdDefs=new Map(),stmt=[],bank=[],present=new Set(),used=new Set();
   const tag=String(tri).padStart(3,'0'),stem='ConicObserverTree'+ix+'A'+tag,scope='Erdos132.ConicForest.F'+ix+'A'+tag;
   function unary(id){
     if(id===0)return 'none';const key='r'+id;
     if(!rowDefs.has(id)){
       const r=get(clean,id),rem=x=>'⟨'+lpoly(x[0])+','+x[1]+','+lpoly(x[2])+'⟩',ret=x=>'⟨'+lpoly(x[0])+','+lpoly(x[1])+'⟩';
       rowDefs.set(id,'private def '+key+' : Reduction := ⟨'+[lpoly(r.raw),r.scale,list(r.removals,rem),list(r.radical,ret),lpoly(r.out)].join(',')+'⟩');
     }return '(some '+key+')';
   }
   function witness(prev,raw,h,next){
     if(!raw&&h)throw Error('trivial raw constraint changed');
     if(raw&&get(clean,raw).out!==h)throw Error('unary disagreement');
     let gcd='none';
     if(next!==prev&&next!==h){
       const b=get(join,[prev,h].sort((x,y)=>x-y).join(','));if(b.out!==next)throw Error('gcd disagreement');
       const key='b'+b.a+'_'+b.b;
       if(!gcdDefs.has(key))gcdDefs.set(key,'private def '+key+' : Bezout := ⟨'+[lpoly(b.a),lpoly(b.b),lpoly(b.out),b.scale,lpoly(b.u),lpoly(b.v)].join(',')+'⟩');
       gcd='(some '+key+')';
     }
     return '⟨'+unary(raw)+','+gcd+','+lpoly(next)+'⟩';
   }
   const i=Math.floor(tri/36),j=Math.floor(tri/6)%6,k=tri%6,letters=Array(7).fill(-1);
   [i,j,k].forEach((v,index)=>letters[F.triangle[index]]=v);
   function descend(level,prefix,now){
     if(now===one)return '.reject';
     if(level===4){
       const word=letters.join(''),expected=get(allStars,word),p=now===0?null:pool[now];
       if(JSON.stringify(expected)!==JSON.stringify(p)||present.has(word)||claimed.has(word))throw Error('mislabeled parameter leaf');
       const code=letters.reduce((s,n,k)=>s+n*6**k,0);present.add(word);claimed.add(word);bank.push([code,now]);
       return '.keep';
     }
     const children=[];
     for(let h=0;h<6;h++){
       const slot=[level,prefix,h].join(','),row=get(data.steps,slot);if(row.start!==now||used.has(slot))throw Error('prefix state mismatch');used.add(slot);
       let p=now;const steps=[];for(const [raw,cleaned,next] of row.path){steps.push(witness(p,raw,cleaned,next));p=next;}
       if(p!==row.out)throw Error('wrong final carrier');
       letters[other[level]]=h;children.push('('+list(steps)+','+descend(level+1,6*prefix+h,p)+')');
     }
     return '(.split '+list(children)+')';
   }
   const ini=data.initial;if(!ini)throw Error('missing chart initial');const start=witness(0,ini.initial,ini.out,ini.out),tree=descend(0,0,ini.out);
   if(used.size!==data.steps.size)throw Error('unreachable supplied premise');
   const bankText=list(bank,r=>'('+r[0]+','+lpoly(r[1])+')');
   stmt.push('import PhysicalConicCoordinatePackets','import ConicObserverDecisionTree','','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
     'namespace '+scope,'open Erdos132.ConicReduction','open Erdos132.ConicForest','',...rowDefs.values(),...gcdDefs.values(),'',
     'def packet : ChartClaim :=','  ⟨'+[i,j,k,list(other),start,tree,bankText].join(',')+'⟩','',
     'theorem checked : chartGrade '+f+' '+c+' packet=true := by decide','','end '+scope,'#print axioms '+scope+'.checked','');
   out.push({stem,source:stmt.join('\n'),tri,bank:bank.map(r=>[r[0],pool[r[1]]]),prefixChecks:used.size});
 }
 if(claimed.size!==allStars.size||out.length!==215)throw Error('incomplete chart bank');return out;
}
module.exports=chartSources;
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),
   {generate}=require('./certify-conic-spoke-elimination.js'),families=read('seven-five-family-conics.json'),charts=read('seven-five-conic-stars.json');
 const [sid,output,stride]=process.argv.slice(2),shard=Number(sid),width=Number(stride||16);
 if(!Number.isInteger(shard)||!Number.isInteger(width)||width<1||shard<0||shard>=width)throw Error('invalid shard');
 fs.mkdirSync(output,{recursive:true});let seq=0;const manifest=[];
 for(const f of families)for(const r of chartSources(f,charts.find(c=>c.idx===f.idx),generate)){
   if(seq++%width!==shard)continue;fs.writeFileSync(path.join(output,r.stem+'.lean'),r.source);
   manifest.push({module:r.stem,family:f.idx,tri:r.tri,leaves:r.bank.length,prefixChecks:r.prefixChecks,sha256:crypto.createHash('sha256').update(r.source).digest('hex')});
 }
 fs.writeFileSync(path.join(output,'trace-manifest.json'),JSON.stringify(manifest)+'\n');
 console.log(JSON.stringify({shard,width,modules:manifest.length,leaves:manifest.reduce((s,r)=>s+r.leaves,0)}));
}
