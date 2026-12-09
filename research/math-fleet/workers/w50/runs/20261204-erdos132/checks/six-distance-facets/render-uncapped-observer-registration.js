'use strict';
const fs=require('node:fs'),path=require('node:path');
const pad=(i,w=2)=>String(i).padStart(w,'0');
const pairKey=(a,b,h)=>(BigInt(a)*131072n+BigInt(b))*5n+BigInt(h);
const tripleKey=(a,b,c,x,y,z)=>((BigInt(a)*131072n+BigInt(b))*131072n+BigInt(c))*125n+BigInt(x)*25n+BigInt(y)*5n+BigInt(z);
const pointKey=(r,ss,cs)=>[r,...ss,cs].join('/');
const power=c=>64**Number(c),mass=digits=>[...digits].reduce((s,d)=>s+power(d),0),rays=s=>Array.from({length:7},(_,i)=>Math.floor(s/5**i)%5);
function records(report){
 const {roots,proof}=report,{acceptedLayers,obstructions,frequencyCases}=proof;
 const obs=obstructions.map(([r,s,c],i)=>[r,s,c,i]);
 const hist=(a)=>a.reduce((n,v,i)=>n+v*power(i),0);
 const budget=new Map();for(const [r,s,c,f]of frequencyCases)if(s.length===3){
  if(f.reduce((a,b)=>a+b,0)!==45)throw Error('expected a ten-site histogram');
  const cost=f.map(x=>x>0?Math.max(0,12-x):0);if(cost.reduce((a,b)=>a+b,0)-Math.max(...cost)<=10)throw Error('positive residual could survive');
  budget.set(hist(f),f);
 }
 const result=roots.map((root,r)=>{
  const gram=[new Map(),new Map(),new Map()],retained=acceptedLayers.filter(t=>t[0]===r),stars=retained.filter(v=>v[1].length===1).map(v=>v[1][0]),branches=new Map(),good=new Set();
  const key=(s,c)=>s.length===1?BigInt(s[0]):s.length===2?pairKey(...s,c):tripleKey(...s,...c);
  for(const [rr,ss,cs,id] of obs)if(rr===r)gram[ss.length-1].set(key(ss,cs),id);
  for(const [,s,c]of retained){if(s.length===2){const [a,b]=s;if(!branches.has(a))branches.set(a,[]);branches.get(a).push([b,+c]);}if(s.length===3)good.add(key(s,c));}
  const count=[0,0,0,0],q=mass(root.word),ray=new Map(stars.map(s=>[s,mass(rays(s))]));
  for(const a of root.hits)if(!stars.includes(a)&&!gram[0].has(BigInt(a)))throw Error('unregistered singleton');
  for(const a of stars)for(const b of stars)if(a<b)for(let h=0;h<5;h++){
   if(!(branches.get(a)||[]).some(([v,k])=>v===b&&k===h)&&!gram[1].has(pairKey(a,b,h)))throw Error('unregistered pair');
  }
  for(const [a,neighbours]of branches)for(const [b,x]of neighbours)for(const [c,y]of neighbours)if(b<c)
   for(const [d,z]of (branches.get(b)||[]))if(d===c){
    const k=tripleKey(a,b,c,x,y,z),f=q+ray.get(a)+ray.get(b)+ray.get(c)+power(x)+power(y)+power(z);count[0]++;
    if(good.has(k)){count[1]++;continue;}if(gram[2].has(k)){count[2]++;continue;}if(budget.has(f)){count[3]++;continue;}throw Error('unregistered triangle');
   }
  return {root,stars,branches,gram,ray,count,q};
 });
 return {result,budget};
}
function render(report,out){
 const {result,budget}=records(report),schedule=['UncappedObserverRegistration'];
 function emit(name,imports,ns,body){const l=['module','prelude',...imports.map(k=>'public import '+k),'public import Init.Tactics','@[expose] public section','noncomputable section','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace Erdos132.UncappedObserverRegistration.'+ns,'open Erdos132.UncappedObserverRegistration',...body,'end Erdos132.UncappedObserverRegistration.'+ns,'end',''];fs.writeFileSync(path.join(out,name+'.lean'),l.join('\n'));schedule.push(name);}
 function index(name,type,entries,renderValue,body){entries=[...entries].sort(([a],[b])=>a<b?-1:a>b?1:0);
  function rec(lo,hi){if(lo>=hi)return '.empty';let mid=(lo+hi)>>1,[k,v]=entries[mid],a=rec(lo,mid),b=rec(mid+1,hi),expr='(.node '+k+' '+renderValue(v)+' '+a+' '+b+')';
   if(hi-lo>=12){let n=name+mid;body.push('def '+n+' : Index '+type+' := '+expr);return n;}return expr;}
  let t=rec(0,entries.length);body.push('def '+name+' : Index '+type+' := '+t);
 }
 const hb=[];index('histograms','Nat',[...budget.keys()].map(k=>[k,k]),v=>String(v),hb);emit('UncappedObserverHistograms',['UncappedObserverRegistration'],'Shared',hb);
 const sum=[0,0,0,0];for(const [r,v] of result.entries()){
  for(let j=0;j<4;j++)sum[j]+=v.count[j];const {root,stars,branches,gram,ray,q}=v;
  const prefix='UncappedRegistrationR'+pad(r),ns='R'+r,body=[],table='Erdos132.UncappedSevenFinish.Table'+r;
  index('arcs','(List Arc)',branches,arr=>'['+arr.map(([b,h])=>'⟨'+b+','+h+'⟩').join(',')+']',body);
  for(let j=0;j<3;j++)index('gram'+j,'Nat',gram[j],String,body);
  index('ray','Nat',ray,String,body);
  body.push('def bank : Bank := ⟨['+root.hits+'],['+stars+'],arcs,gram0,gram1,gram2,ray,'+q+',Shared.histograms,'+table+'.bank⟩');
  emit(prefix+'Data',['UncappedObserverHistograms','UncappedSevenTable'+pad(r)+'Data'],ns,body);
  const roots=[],pairPages=[],triples=[];let serial=0;
  function page(suffix,contents){const name=prefix+suffix;emit(name,[prefix+'Data'],ns,contents);return name;}
  roots.push(page('First',['theorem firstChecked : firstPass bank=true := by decide']));
  for(let j=0;j<stars.length;j+=3){const chunk=stars.slice(j,j+3),part=chunk.map(a=>'theorem pair'+a+' : pairPass bank '+a+'=true := by decide');pairPages.push(page('Pair'+pad(j,3),part));}
  for(const a of stars){
   const edges=branches.get(a)||[],checks=[];
   for(const [b,h]of edges){const n='edge'+serial;serial++;checks.push([n,'theorem '+n+' : fromPair bank '+a+' ⟨'+b+','+h+'⟩=true := by decide']);}
   for(let j=0;j<checks.length;j+=2){const name=page('Triple'+pad(a,5)+'P'+pad(j,3),checks.slice(j,j+2).map(x=>x[1]));triples.push(name);}
   const sub=checks.map(x=>x[0]);const fin=prefix+'Star'+pad(a,5);
   const importPages=Array.from({length:Math.ceil(checks.length/2)},(_,i)=>prefix+'Triple'+pad(a,5)+'P'+pad(i*2,3));
   let term='theorem from'+a+' : fromStar bank '+a+'=true := by\n';
   if(!edges.length)term+='  rfl';else term+='  change ['+edges.map(([b,h])=>'⟨'+b+','+h+'⟩').join(',')+'].all (fromPair bank '+a+')=true\n  simp only [List.all_cons,List.all_nil,'+sub.join(',')+',Bool.and_true]';
   emit(fin,importPages.length?importPages:[prefix+'Data'],ns,[term]);roots.push(fin);
  }
  const resolve=(kind,names)=>'theorem '+kind+'All (i : Nat) (hit : i∈bank.stars) : '+(kind==='pairPass'?'pairPass':'fromStar')+' bank i=true := by\n  change i∈(['+stars+'] : List Nat) at hit\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit\n'+
    (stars.length===0?'  exact False.elim hit':stars.length===1?'  subst i\n  exact '+names[0]:'  rcases hit with '+stars.map(()=>'rfl').join('|')+'\n'+names.map(n=>'  · exact '+n).join('\n'));
  emit(prefix+'Complete',[...roots,...pairPages],ns,[resolve('pairPass',stars.map(a=>'pair'+a)),resolve('fromStar',stars.map(a=>'from'+a)),'#print axioms pairPassAll','#print axioms fromStarAll']);
 }
 fs.writeFileSync(path.join(out,'UncappedRegistrationSchedule.txt'),schedule.join('\n')+'\n');
 return {modules:schedule.length,observedTriangles:sum[0],retained:sum[1],signed:sum[2],budgeted:sum[3],differentHistograms:budget.size};
}
module.exports={records,render};
if(require.main===module){const dir=process.argv[2],out=process.argv[3],bank=JSON.parse(fs.readFileSync(path.join(dir,'seven-anchor-word-banks.json'),'utf8')),report=require(path.join(path.resolve(dir),'check-eleven-sparse-seven-four-hue.js'))(bank,true);console.log(JSON.stringify(render(report,out)));}
