'use strict';
const fs=require('node:fs'),path=require('node:path'),dir=process.env.W248_PACKET_DIR||__dirname;
const read=name=>JSON.parse(fs.readFileSync(path.join(dir,name)));
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function integralLayers(K){
 const layers=[[[1,0,0,1]]],seen=new Set(['1,0,0,1']);
 for(let h=1;h<=K;h++){const next=[];for(const [a,b,c,d]of layers[h-1])for(const x of [[a,b+a,c,d+c],[a,b-a,c,d-c],[b,-a,d,-c],[-b,a,-d,c]]){const key=x.join();if(seen.has(key))continue;seen.add(key);next.push(x);}layers.push(next);}
 return layers;
}
function control(q){
 const layers=integralLayers(q.K),expected=new Map(q.losses),aggregate={levels:q.levels,positive:0,matrixReductions:0,largest:0};
 for(let n=q.first;n<=q.last;n++){
  const mult=new Map(),summary=[];let loss=0,pairs=0,ambiguous=0,max=1;
  const mod=x=>(x%n+n)%n;
  for(const [h,A]of layers.entries()){
   for(const [a,b,c,d]of A){const key=((mod(a)*n+mod(b))*n+mod(c))*n+mod(d),old=mult.get(key)||0;
    mult.set(key,old+1);aggregate.matrixReductions++;
    if(old){loss++;pairs+=old;if(old===1)ambiguous++;}max=Math.max(max,old+1);
   }
   if(loss)summary.push([h,loss,pairs,ambiguous,max]);
  }
  if(!equal(summary,expected.get(n)||[]))throw Error('independent literal signed BFS '+[q.K,n]);
  if(loss)aggregate.positive++;aggregate.largest=Math.max(aggregate.largest,max);
 }
 return aggregate;
}
function stats(q){
 const fib=[0,1];for(let i=2;i<=35;i++)fib.push(fib[i-1]+fib[i-2]);
 const base31=4*fib[33],delta=4*fib[31],rows=new Map(q.losses),minima=[],totals={};
 let lowS=Infinity,lowD=Infinity,wS=[],wD=[];
 for(let n=q.first;n<=q.last;n++){
  const ls=new Map();
  for(const [h,l,p,c,m]of rows.get(n)||[]){if(!Number.isInteger(l)||l<1||p<l||c>l||m<2||h>31)throw Error('exact loss invariants');
   ls.set(h,l);const t=totals[h]||[0,0,0,0];totals[h]=[t[0]+l,t[1]+p,t[2]+c,Math.max(t[3],m)];}
  const s=base31-(ls.get(31)||0)+(ls.get(30)||0),d=delta-(ls.get(31)||0)+2*(ls.get(30)||0)-(ls.get(29)||0);
  if(s<lowS){lowS=s;wS=[n];}else if(s===lowS)wS.push(n);
  if(d<lowD){lowD=d;wD=[n];}else if(d===lowD)wD.push(n);
 }
 return {K:q.K,range:[q.first,q.last],levels:q.levels,exceptional:rows.size,terminalException:Math.max(...rows.keys()),totals,minimumSphere31:lowS,sphereWitness:wS,minimumGrowth:lowD,growthWitness:wD};
}
if(require.main===module){
 const q=read('complete-signed-ball-losses-7002-18806.json'),source=read('upper-all-principal-through-62.json'),s=stats(q);
 if(!equal(q.losses.map(([n])=>n),source.principal.map(([n])=>n))||s.minimumSphere31!==14097300||s.minimumGrowth!==5384064||!equal(s.sphereWitness,[7188])||!equal(s.growthWitness,[7188]))throw Error('physical upper-level count');
 const checks=[15,18,20].map(k=>control(read('signed-loss-control-'+k+'.json')));
 console.log(JSON.stringify({upper:s,controls:checks}));
}
module.exports={control,stats};
