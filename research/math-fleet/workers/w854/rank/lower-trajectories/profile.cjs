"use strict";
// Numerical search for lower-bound trajectories under the registered 850-step limit.
// Run with node profile.cjs; a physical odd sieve counts each potentially prime position.
const path=require("node:path"),fs=require("node:fs");
const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,"../meissel",p),"utf8"));
const profile=function(rankData,hybrid,mode,extra=[]) {
 const ceil=590237761,threshold=mode,primes=[];for(let i=2;i<=threshold;i++){if(primes.every(p=>p*p>i||i%p))primes.push(i)}
 const words=new Uint32Array(((ceil>>1)>>>5)+1);words.fill(0xffffffff);words[0]&=~1;for(const p of primes.slice(1)){for(let j=p*p>>1;j<=ceil>>1;j+=p)words[j>>>5]&=~(1<<(j&31))}
 const pc=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24};
 const small=new Uint16Array(words.length),large=new Uint32Array((words.length>>>10)+1);let sum=1;
 for(let j=0;j<words.length;j++){if(!(j&1023))large[j>>>10]=sum;small[j]=sum-large[j>>>10];sum+=pc(words[j])}
 function rough(x){let i=Math.floor((x-1)/2),w=i>>>5,u=(i&31)+1;return large[w>>>10]+small[w]+pc(words[w]&(u===32?-1:(1<<u)-1))}
 const t=[1868322,5439831,13035617,30841311];const all=rankData.map(v=>({x:v.x,r:v.rank,rough:rough(v.x)}));
 const special=[...hybrid.map(v=>({x:v.x,r:v.rank,tag:'hybrid'})),{x:94085731,r:5439846,tag:'upstream'},{x:590237761,r:30841326,tag:'upstream'},...extra].map(v=>({...v,rough:rough(v.x)}));let exs=new Map(all.concat(special).map(v=>[v.x,v]));
 const exact0=all.filter(v=>v.x<=710000);for(let p of exact0)p.tag='small';
 function run(points,verbose=false){let cycles=[],seen=new Set,lower=0;
  for(let k=16;k<=19;k++){let a=1, steps=[],prev=-1;while(a<t[k-16]&&steps.length<850){let x=k*(a+1322164)-20868474,l=0,r=points.length;while(l<r){let m=(l+r)>>>1;if(points[m].x<=x)l=m+1;else r=m}
    let left=l?points[l-1].r:0,right=l<points.length?points[l].r-(points[l].rough-rough(x)):0,n=Math.max(a,Math.max(left,right,rough(Math.min(x,threshold*threshold)))+1);if(verbose)steps.push({a,x,n,lo:l?points[l-1].x:null,hi:l<points.length?points[l].x:null,side:left>=right?"lo":"hi"});else steps.push(n);
    if(n===a)break;a=n}
    cycles.push({k,a,n:steps.length,ok:a>=t[k-16],steps:verbose?steps:undefined})}return cycles}
 const sorted=m=>[...m.values()].sort((a,b)=>a.x-b.x);let full=run(sorted(exs));if(full.some(v=>!v.ok))throw Error("full reference failed");let selected=new Map(special.concat(exact0).map(v=>[v.x,v]));let only=run(sorted(selected));
 const additions=[];for(let it=0;it<817;it++){let fail=run(sorted(selected),true).find(v=>!v.ok);if(!fail)break;let last=fail.steps.at(-1),orig=rankData.filter(v=>v.x<=last.x).at(-1), hi=rankData.filter(v=>v.x>last.x)[0];let candidates=all.filter(p=>!selected.has(p.x)).sort((a,b)=>Math.abs(a.x-last.x)-Math.abs(b.x-last.x)).slice(0,10),test=[];for(let c of candidates){let tp=new Map(selected);tp.set(c.x,c);let val=run(sorted(tp))[fail.k-16];test.push({c,a:val.a,ok:val.ok,n:val.n})}test.sort((a,b)=>b.a-a.a||a.n-b.n);if(!test.length||test[0].a<=fail.a){selected=exs;break}let chosen=test[0].c;selected.set(chosen.x,chosen);additions.push(chosen.x)}
 for(let p of sorted(selected).reverse()){if(p.tag)continue;selected.delete(p.x);if(run(sorted(selected)).some(v=>!v.ok))selected.set(p.x,p)}
 let sel=sorted(selected),res=run(sel,true);return {threshold,only:only.map(({k,a,n,ok})=>({k,a,n,ok})),full:full.map(({k,n})=>({k,n})),exact:sel.map(({x,r,tag})=>[x,r,tag||null]),cycle:res.map(({k,a,n,ok})=>({k,a,n,ok})),coverage:res.map(r=>r.steps.reduce((acc,e)=>(acc[e.side]++,acc),{lo:0,hi:0})),additional:sel.filter(z=>!z.tag).length,trajectories:res.map(r=>r.steps)};
};
const all=read("all-anchors.json").certificate.all_817,anchors=read("hybrid-windows.json").anchors;
const p=process.argv[2]?Number(process.argv[2]):8191;
console.log(JSON.stringify(profile(all,anchors,p)));
