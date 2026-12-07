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
function setup(q){
 const G=field(q),X=Array.from({length:q},(_,t)=>G.val([t,t*t,t**3]));
 need(b3(X,G),"common field parent");
 const charts=[X.slice(0,4),X.slice(2,7),X.filter((_,i)=>i%2===0)].map((xs,j)=>xs.map(v=>G.plus(v,G.val([j+2,j*j,2*j]))));
 const gaps=charts.map(xs=>{
   const out=new Map();for(const a of xs)for(const b of xs)if(a!==b)out.set(G.plus(a,b,-1),[a,b]);return out;
 });
 let proper=0;
 for(const xs of charts)for(const a of xs)for(const b of xs)for(const c of xs)for(const d of xs){
   if(a===c||a===d||b===c||b===d)continue;
   const v=G.plus(G.plus(a,b),G.plus(c,d),-1);
   need(!gaps.some(g=>g.has(v)),"mixed proper difference");proper++;
 }
 const dirs=[[1,0,0],[0,1,1]].map(v=>new Set(Array.from({length:q},(_,t)=>G.val(v.map(x=>x*t)))));
 function colour(a,b){
   const d=G.plus(a,b,-1);
   const k=gaps.findIndex(g=>g.has(d));
   if(k>=0)return k;
   const l=dirs.findIndex(g=>g.has(d));return l<0?-1:gaps.length+l;
 }
 return {G,charts,gaps,dirs,colour,proper};
}
function test(P,C){
 const {G,charts,gaps,dirs,colour}=C,r=charts.length;
 if(!P.length)return null;
 const bad=P.map(a=>P.filter(b=>a!==b&&colour(a,b)<0).length),B=bad.reduce((s,x)=>s+x,0)/2;
 const anchor=P[bad.indexOf(Math.min(...bad))],first=P.filter(x=>x!==anchor&&colour(x,anchor)<0);
 need(first.length**2<=2*B,"anchor budget");
 const covered=new Set(),extra=new Set();
 let lineCount=0,chartCount=0;
 function line(c,point){
   lineCount++;
   for(const x of P)if(dirs[c].has(G.plus(x,point,-1)))covered.add(x);
 }
 for(let d=0;d<dirs.length;d++)line(d,anchor);
 for(let a=0;a<r;a++){
   const members=P.filter(x=>x!==anchor&&colour(x,anchor)===a);
   if(!members.length)continue;
   const nb=members.map(x=>members.filter(y=>x!==y&&colour(x,y)<0).length);
   const root=members[nb.indexOf(Math.min(...nb))],edge=gaps[a].get(G.plus(root,anchor,-1));
   for(const v of charts[a]){
      covered.add(G.plus(anchor,G.plus(edge[0],v,-1)));
      covered.add(G.plus(anchor,G.plus(v,edge[1],-1)));
   }
   chartCount+=2;
   for(let d=0;d<dirs.length;d++)line(d,root);
   for(const x of members){
     if(x!==root&&colour(x,root)<0)extra.add(x);
     else need(covered.has(x),"covered chart neighbours");
   }
 }
 need(extra.size**2<=2*r*B&&lineCount<=dirs.length*(r+1)&&chartCount<=2*r,"secondary budget");
 for(const x of P)need(x===anchor||first.includes(x)||extra.has(x)||covered.has(x),"global coverage");
 return {B,removed:first.length+extra.size+1,carriers:lineCount+chartCount};
}
function run(){
 const C=setup(7),G=C.G;
 const sites=[...new Set([...C.charts[0],...C.charts[1].slice(0,3),...C.charts[2].slice(0,2),G.val([0,1,2]),G.val([0,2,3]),G.val([1,1,2]),G.val([4,3,5])])].slice(0,13);
 let tested=0,exact=0,withBad=0,maxBad=0,maxRemoved=0;
 for(let mask=1;mask<2**sites.length;mask++){
   const result=test(sites.filter((_,i)=>mask&(1<<i)),C);tested++;
   if(result.B)withBad++;else exact++;
   maxBad=Math.max(maxBad,result.B);maxRemoved=Math.max(maxRemoved,result.removed);
 }
 return {q:7,sites:sites.length,charts:C.charts.length,lines:C.dirs.length,properChecks:C.proper,tested,exact,withBad,maxBad,maxRemoved};
}
console.log(JSON.stringify(run(),null,2));
