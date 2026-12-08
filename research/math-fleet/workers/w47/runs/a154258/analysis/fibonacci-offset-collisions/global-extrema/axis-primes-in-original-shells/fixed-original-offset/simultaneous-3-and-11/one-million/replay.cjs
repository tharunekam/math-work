"use strict";
const fs=require("node:fs"),path=require("node:path");
const {replayAll,unpackLucas}=require("./primality.cjs");
const root=__dirname;
const txt=k=>fs.readFileSync(path.join(root,k),"utf8");
const read=k=>JSON.parse(txt(k));
const check=(ok,why)=>{if(!ok)throw Error(why)};
const index=i=>String(i).padStart(2,"0");
const meta=read("complete-prime-data.json"),two=read("shared-primes.json"),off=read("joint-proper-divisors.json"),on=read("separate-witnesses.json");
const A=read("axis-shifts.json"),rows=meta.records.flatMap(k=>read("records-"+k+".json")),div=new Map(meta.records.flatMap(k=>read("divisors-"+k+".json")));
const rich=Array.from({length:7},(_,i)=>read("both-match-"+index(i)+".json")).flat();
const upperDir="../../forced-roots-all-primes/";
const old=new Map(Array.from({length:12},(_,i)=>read(upperDir+"records-"+index(i)+".json")).flat().map(([m,ids])=>[m,ids]));
const hiShift=read(upperDir+"shifts.json"),lowShift=read("all-h3-shifts.json");
let fib=[0,1];while(fib.at(-1)<2e12)fib.push(fib.at(-1)+fib.at(-2));
const axis=new Set;for(const sequence of [fib.slice(2),fib.slice(2).map(x=>x*x)]){
 for(let k=1;k<sequence.length&&sequence[k]-sequence[k-1]<=1e12+11;k++)
 for(let j=k-1;j>=0&&sequence[k]-sequence[j]<=1e12+11;j--)axis.add(sequence[k]-sequence[j])}
const dict=new Map;for(let j=2;fib[j]**2<=1e12;j++)for(let i=2;fib[i]+fib[j]**2<=1e12;i++){const v=fib[i]+fib[j]**2;if(v%2!==1||v===3)continue;if(!dict.has(v))dict.set(v,[]);dict.get(v).push([i,j])}
const shifts=[...dict.keys()].sort((a,b)=>a-b),gates=shifts.filter(v=>axis.has(Math.abs(v-3)));
check(shifts.join()===lowShift.map(r=>r[0]).join(),"unrestricted shift domain");check(gates.join()===A.map(r=>r[0]).join(),"axis domain");
const allroots=[...off,...on].map(r=>r[0]).sort((a,b)=>a-b);check(allroots.join()===[...old.keys()].sort((a,b)=>a-b).join()&&allroots.length===6887,"h11 population");
let targets=new Set,proper=0,axPos=0;for(const [m,x]of on){check(gates.includes(x)&&m*m+3-x>=3,"separating axis");targets.add(m*m+3-x);axPos++}
for(const [m,ds]of off){const upto=gates.filter(x=>m*m+3-x>=3);check(ds.length===upto.length,"axis exhaustion");for(let i=0;i<ds.length;i++){const p=m*m+3-upto[i],q=ds[i];check(Number.isInteger(q)&&1<q&&q<p&&p%q===0,"axis composite");proper++}}
check(off.map(r=>r[0]).join()===rows.map(r=>r[0]).join(),"both root list");
let small=[];for(let n=2;n<=2000;n++)if(small.every(q=>n%q!==0))small.push(n);
let pol=0,neg=0,labels=0,overlap={},balanced={},lim=null;
for(let j=0;j<rows.length;j++){const [m,ids]=rows[j],pos=new Set(ids),large=new Map(div.get(m)),existing=old.get(m),seenHi=existing.map(k=>m*m+11-hiShift[k][0]),ps=new Set; targets.add(m);
 let bigCt=0;for(let i=0;i<shifts.length;i++){const v=shifts[i],p=m*m+3-v;if(p<3)break;const present=pos.has(i);
  if(present){check(!axis.has(Math.abs(v-3)),"off axis");targets.add(p);ps.add(p);pol++;labels+=dict.get(v).length}
  else{neg++;if(large.has(i)){const q=large.get(i);check(Number.isInteger(q)&&q>2000&&q<p&&p%q===0,"stored divisor");bigCt++}else check(small.some(q=>q<p&&p%q===0),"small divisor")}}
 check(bigCt===large.size&&pos.size===ids.length&&ps.size===pos.size,"candidate accounting");
 const shared=seenHi.filter(q=>ps.has(q));const ex=two[j];check(ex[0]===m&&ex[1]===ps.size&&ex[2]===seenHi.length&&shared.join()===ex[3].join(),"intersection");overlap[shared.length]=(overlap[shared.length]||0)+1;
 const [mr,k,edges]=rich[j];check(mr===m,"matching root");const bins=[new Set,new Set,new Set],sides=[0,0];for(const [side,p,i,t]of edges){check(side===0||side===1,"side");const h=side?11:3;check((side?seenHi.includes(p):ps.has(p))&&i>=2&&t>=2&&p+fib[i]+fib[t]**2===m*m+h,"matching equation");const vals=[p,i,t];vals.forEach((v,a)=>{check(!bins[a].has(v),"repeated coordinate");bins[a].add(v)});sides[side]++}
 check(k===Math.min(...sides)&&k>=(m===5273?7:8),"balanced matching");balanced[k]=(balanced[k]||0)+1;
 if(m===5273){let byT=new Map;for(const [h,pop]of [[3,[...ps]],[11,seenHi]])for(const p of pop){const x=m*m+h-p;for(let t=2;fib[t]**2<x;t++){const i=fib.indexOf(x-fib[t]**2,2);if(i<0)continue;if(!byT.has(t))byT.set(t,[]);byT.get(t).push([h,p,i])}}
 check(byT.size===16&&JSON.stringify(byT.get(7))==="[[11,12874019,36]]"&&JSON.stringify(byT.get(17))==="[[11,10323779,36]]"&&edges.length===15,"optimum blocker");lim=m}
}
const graph=meta.lucas_files.flatMap(k=>unpackLucas(txt("lucas/"+k)));const certified=replayAll(graph,[...targets]);check(JSON.stringify(certified)===JSON.stringify(meta.primality),"Lucas targets");
check(lim===5273&&axPos===6374&&rows.length===513&&pol===24498&&labels===25154&&pol+neg===319086&&overlap[0]===96,"headline");
console.log(JSON.stringify({both:rows.length,separating_axis_primes:axPos,axis_proper_divisors:proper,positive:pol,negative:neg,labels,overlap,balanced,unique_balanced_minimizer:lim,certified}));
