"use strict";
function factory(read, L) {
 const mod=s=>{const m={exports:{}};new Function('module',s)(m);return m.exports;};
 const input=k=>k==='../../conditioned-sources.json'?read('conditioned-sources.json'):read('kernel/inputs/'+k),core=mod(read('kernel/shell49.js')).open(input),n=core.n;
 const old=JSON.parse(input('prior/graph-sources-and-inputs.json'));
 const tn=Object.keys(old).find(k=>k.endsWith('/tangent-references53.js')),gn=Object.keys(old).find(k=>k.endsWith('/four-block-certificate.js'));
 const hook='function plane(f){const t=M.exports.makeTangent(f,groups,';
 if(old[tn].split(hook).length!==2)throw Error('unexpected tangent adapter');
 old[tn]=old[tn].replace(hook,'function plane(f,partition=groups){const t=M.exports.makeTangent(f,partition,');
 old[gn]=mod(read('stronger-block-KL.js')).improve(old[gn]);
 const g=mod(read('graph-features.js')).factory(core.A,core.d,old,core.eng,n);
 const part=[[11,6,7,8,6,11],[15,2,7,8,2,15],[8,9,7,8,17],[9,7,8,9,7,9]];
 if(part.some(p=>p.reduce((a,b)=>a+b,0)!==n))throw Error('partition sum');
 const trimmed=({base,cost})=>({base,cost});
 function seedList(){
   const seen=new Set(),ans=[];for(const [i,f] of JSON.parse(read('old-centres.json')).entries()){
     if(f.length!==n+1||f[0]!==0||new Set(f).size!==n+1)throw Error('permutation seed');
     const v=f.slice(0,n).map(j=>j===n?f[n]:j),which=i<42?1:0,key=v.join(',')+'/'+which;
     if(v.length!==n||new Set(v).size!==n||v.some(j=>!Number.isSafeInteger(j)||j<0||j>=n))throw Error('invalid projected seed');
     if(!seen.has(key)){ans.push([v,which]);seen.add(key);}
   }return ans;
 }
 function standard(){return g.t.initial(JSON.parse(read('old-lists.json'))).map(trimmed);}
 function seeds(start,stop){return seedList().slice(start,stop).map(([v,j])=>trimmed(g.t.plane(v,part[j])));}
 function scalar(){
   const one=mod(read('conditioned-direct.js')).run(core,input,L).one,local=one.T.priced(L,true,true,core.p.gram);
   return {n,L,local,cuts:local.failures.length?one.M.thresholds(L,local):[]};
 }
 function search(prices,planes,emit){
   const K=core.eng.assemble(n,core.A,core.d),src={...K.std},data={...K.data};
   for(const [key,v] of Object.entries(old)){const name=key.split('/').at(-1),path=key.startsWith('arithmetic/')?'../../'+key:name;if(key.endsWith('.js'))src[name]=src[path]=v;else data[name]=data[path]=JSON.parse(v);}
   const R=K.runtime({sources:src,data}),gram=R.get('primitive-gram53').gram(n),fe=g.t.features(L,prices.local,prices.cuts,planes),count=6+planes.length,history=JSON.parse(old[Object.keys(old).find(k=>k.endsWith('/order53-selections.json'))]);
   const dirs=[],known=new Set();function add(v){const row=Array.from({length:count},(_,j)=>v[j]||0),key=row.join(',');if(!known.has(key)&&row.some(t=>t)){known.add(key);dirs.push(row);}}
   history[58].directions.forEach(add);for(let i=0;i<count;i++){const v=Array(count).fill(0);v[i]=1;add(v);}
   const seen=new Set(),stats=[];let total=0;for(let i=0;i<fe.tests.length;i+=24){
     const cb=f=>{const sparse=f.flatMap((v,j)=>v===j?[]:[j,v]),key=sparse.join(',');if(fe.tests.length<=24||!seen.has(key)){if(fe.tests.length>24)seen.add(key);emit(f,sparse,total++);}};
     stats.push(R.get('standard-enumeration').enumerate(n,L,fe.C,fe.tests.slice(i,i+24),dirs,gram,R.get('exact-energy-path').visit,R.get('past-gram').context,cb));
   }return {count:total,stats};
 }
 function close(words){const lhs=256n*BigInt(n*n),rhs=BigInt(L)*1000000000n;const moves=words.map(f=>f.flatMap((v,i)=>v===i?[]:[[i,v]]));let live=words.map((_,i)=>i),planes=[],minimum=null;
   while(live.length){const first=live[0];let z,which=0;for(;which<part.length;which++){const c=g.t.plane(words[first],part[which]);if(c.lower(words[first])*lhs>BigInt(L)*c.scale&&moves[first].reduce((s,[i,j])=>s+BigInt(c.cost[i][j]),BigInt(c.base))*lhs>rhs){z=c;break;}}
    if(!z)return {covered:false,unresolved:live.length,first,planes,minimum};
    let low=null;const rest=[];for(const k of live){const v=moves[k].reduce((s,[i,j])=>s+BigInt(z.cost[i][j]),BigInt(z.base));if(v*lhs<=rhs){rest.push(k);continue;}if(low===null||v<low)low=v;}
    if(low===null)throw Error('nonpositive coverage');planes.push([first,which,live.length-rest.length,String(low)]);minimum=minimum===null||BigInt(minimum)>low?String(low):minimum;live=rest;
   }return {covered:true,leaves:words.length,minimum,planes};
 }
 return {scalar,standard,seeds,seedList,search,close,plane:(f,j)=>g.t.plane(f,part[j]),partitionCount:part.length};
}module.exports={factory};