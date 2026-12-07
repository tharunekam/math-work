"use strict";
function need(x,s){if(!x)throw Error(s);}
const mod=(x,q)=>(x%q+q)%q;
function field(q){
  const val=v=>mod(v[0],q)+q*mod(v[1],q)+q*q*mod(v[2],q);
  const dec=x=>[x%q,Math.floor(x/q)%q,Math.floor(x/(q*q))%q];
  function plus(x,y,sgn=1){const a=dec(x),b=dec(y);return val(a.map((r,i)=>r+sgn*b[i]));}
  return {q,val,dec,plus};
}
function b3(X,G){
  const vals=new Set();
  for(let i=0;i<X.length;i++)for(let j=i;j<X.length;j++)for(let k=j;k<X.length;k++){
    const s=G.plus(G.plus(X[i],X[j]),X[k]);
    if(vals.has(s))return false;vals.add(s);
  }
  return true;
}
function projectedSidon(chart,q){
  const seen=new Set();
  for(let i=0;i<chart.length;i++)for(let j=i;j<chart.length;j++){
    const s=mod(chart[i][1]+chart[j][1],q)+q*mod(chart[i][2]+chart[j][2],q);
    if(seen.has(s))return false;seen.add(s);
  }
  return true;
}
function checkChart(q,alpha,chart){
  const G=field(q),X=chart.map(([a,b,c])=>G.val([a,b+alpha*a,c]));
  need(b3(X,G)&&projectedSidon(chart,q),"modular input");
  const K=new Set(Array.from({length:q},(_,j)=>G.val([j,alpha*j,0])));
  const allowed=new Set(K),carriers=[K];
  for(const x of X){
    const pos=new Set(),neg=new Set();
    for(const y of X){
      const d=G.plus(y,x,-1);
      allowed.add(d);pos.add(d);neg.add(G.plus(x,y,-1));
    }
    carriers.push(pos,neg);
  }
  let cliques=0,maxSize=0;
  function extend(v,options){
    cliques++;maxSize=Math.max(maxSize,v.length);
    need(carriers.some(c=>v.every(z=>c.has(z))),"uncovered clique");
    for(let i=0;i<options.length;i++){
      const z=options[i],compatible=options.slice(i+1).filter(w=>allowed.has(G.plus(w,z,-1)));
      extend(v.concat([z]),compatible);
    }
  }
  extend([0],[...allowed].filter(z=>z!==0));
  const zcounts=Array.from({length:q},(_,z)=>chart.filter(t=>t[2]===z).length).sort((a,b)=>b-a);
  let sliceTests=0,shortTests=0;
  for(let t=1;t<=q;t++){
    const counts=zcounts.slice(0,t),m=counts.reduce((s,x)=>s+x,0);
    need(counts.reduce((s,x)=>s+x*(x-1),0)<=q-1&&m*m<=t*(m+q-1),"Sidon parallel lines");sliceTests++;
  }
  if(alpha===0)for(let z=0;z<q;z++)for(let start=0;start<q;start++)for(let width=1;width<=q;width++){
    const count=chart.filter(x=>x[2]===z&&mod(x[1]-start,q)<width).length;
    need(count*(count-1)<=2*(width-1),"ordinary middle slice");shortTests++;
  }
  return {q,alpha,sites:X.length,cliques,maxSize,sliceTests,shortTests};
}
function cubicFits(chart,q){
  for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++)for(let d=0;d<q;d++)
    if(chart.every(([v,t])=>mod(((a*t+b)*t+c)*t+d,q)===v))return true;
  return false;
}
function run(){
  const configs=[];
  for(const p of [5,7,11])for(const alpha of [0,1,2]){
    const n=Math.min(p,7),chart=Array.from({length:n},(_,t)=>[mod(t**3,p),t,mod(t*t,p)]);
    configs.push(checkChart(p,alpha,chart));
  }
  const q=11,G=field(q),n=7;
  let state=41291;const random=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%q;};
  let lifted;
  for(let attempt=0;attempt<20000;attempt++){
    const trial=Array.from({length:n},(_,t)=>[random(),t,mod(t*t,q)]);
    if(b3(trial.map(x=>G.val(x)),G)&&!cubicFits(trial,q)){lifted=trial;break;}
  }
  need(lifted,"noncubic B3 lift");
  for(const alpha of [0,1,3])configs.push(checkChart(q,alpha,lifted));
  return {noncubicLift:lifted,configs,totalCliques:configs.reduce((s,c)=>s+c.cliques,0),
    sliceTests:configs.reduce((s,c)=>s+c.sliceTests,0),shortTests:configs.reduce((s,c)=>s+c.shortTests,0)};
}
console.log(JSON.stringify(run(),null,2));
