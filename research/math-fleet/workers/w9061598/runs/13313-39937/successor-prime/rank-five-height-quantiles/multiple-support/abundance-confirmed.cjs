"use strict";
const path=require("node:path"),fs=require("node:fs"),assert=require("node:assert/strict");
const {seed}=require("../../replay-rank-five-2p50.cjs");
function fastGraph(labels){const marks=[13313n,39937n,1238926361552897n],roots=[223n,607n,3967n],raw=labels.map(BigInt),factors=[...new Set([...roots,...raw])].sort((a,b)=>a<b?-1:1),fset=new Set(factors);function gcd(a,b){while(b)[a,b]=[b,a%b];return a}const levels=[factors];while(levels.at(-1).length>1){const old=levels.at(-1),next=[];for(let j=0;j<old.length;j+=2)next.push(old[j]*(old[j+1]??1n));levels.push(next)}let rem=levels.at(-1);for(let level=levels.length-2;level>=0;level--){const nodes=levels[level];rem=nodes.map((x,i)=>rem[i>>1]%(x*x))}for(let i=0;i<factors.length;i++){const x=factors[i];if(rem[i]%x||gcd(rem[i]/x,x)!==1n||marks.some(m=>gcd(x,m)!==1n))throw Error('pairwise failure')}
 const permanent=new Set(roots.map(String)),candidates=[];for(const q of raw){if(q<=3967n)continue;let h=q+1n,a=0,M=1n;while(!(h&1n)){a++;h>>=1n}for(const m of marks)while(h%m===0n){h/=m;M*=m}let supp=[],square=false;for(const t of factors){if(t*t>h)break;if(h%t)continue;supp.push(t);h/=t;while(!(h%t)){h/=t;square=true}}if(h>1n){if(!fset.has(h))throw Error('unrecognized residual '+h);supp.push(h)}if(square)continue;if(supp.reduce((x,y)=>x*y,1n)*(1n<<BigInt(a))*M!==q+1n)throw Error('wrong factors');if(supp.some(t=>!permanent.has(String(t))))continue;permanent.add(String(q));const weight=128*a+(M===1n?0:(M**64n).toString(2).length);candidates.push({q:String(q),a,M:String(M),support:supp.map(String),weight})}return {roots,candidates}}
function lowBudgetSearch(graph,seed,N,heights,E,limit=4000000){
 const values=[...graph.roots,...graph.candidates.map(x=>BigInt(x.q))],ix=new Map(values.map((p,i)=>[String(p),i])),sup=graph.candidates.map(r=>r.support.map(p=>ix.get(p))),tips=new Set([0,1,2]);
 for(const p of seed.slice(1)){const j=ix.get(String(p));for(const t of sup[j-3])if(!tips.delete(t))throw Error('invalid seed');tips.add(j)}
 const initialNumer=seed.reduce((s,p)=>s*(BigInt(p)+1n),4194304n),initialDenom=seed.reduce((s,p)=>s*BigInt(p),4196191n);
 const rmin=22169901989008385n,H=2n**400n,cor=[H,H,H,H,H,rmin*rmin];
 const cn=cor.reduce((a,b)=>a*(b+1n),1n),cd=cor.reduce((a,b)=>a*b,1n);
 const hi=Array.from({length:N+1},(_,h)=>{const exponents=[...Array(Math.max(0,h-12)).fill(56),...heights];return exponents.reduce(([a,b],k)=>[a*(1n<<BigInt(k)),b*((1n<<BigInt(k))-1n)],[cn,cd])});
 function first(x){let a=3,b=values.length;while(a<b){const m=(a+b)>>1;if(values[m]<x)a=m+1;else b=m}return a}
 let nodes=0,over=0,empty=0,aborted=false;const survivors=[],counts={};let budgetPruned=0,maxWidth=0;const core=[3n,5n,7n,19n,31n,223n,607n],v2=x=>{let a=0;while(!(x&1n)){a++;x>>=1n}return a};
 function dfs(last,tset,rn,rd,row){if(aborted||survivors.length)return;if(++nodes>limit){aborted=true;return}
   const len=row.length,k=N-25-len,h=N-13-len,all=[...core,...row],v=all.reduce((s,q)=>s+v2(q+1n),0),B=all.reduce((s,q)=>s*q,1n).toString(2).length,extra=Math.max(0,16-len),t=N-24-len-extra;const width=B+56*extra+E*t;maxWidth=Math.max(maxWidth,width);if(width>=4000)throw Error("word width "+width);if(989+v+B+112*extra+2*E*t<=3328){budgetPruned++;return}if(k<0||h<12)throw Error("support accounting");const [num,den]=hi[h];if(len>=16 && rn*num>=rd*den){
     survivors.push(row.map(String));counts[len]=(counts[len]||0)+1;return;
   }
   if(!k)return;
   const dy=rd*hi[12][1],gap=dy-rn*hi[12][0],qMax=gap>0n?BigInt(k)*dy/gap:(1n<<56n)-1n;
   const nextFloor=rn/(rd-rn)+1n,lo=first(nextFloor>last?nextFloor:last);let used=0;
   for(let j=lo;j<values.length&&values[j]<=qMax;j++){const ss=sup[j-3];if(!ss.every(t=>tset.has(t)))continue;
     const q=values[j],n=rn*(q+1n),d=rd*q;if(n>=d){over++;continue}const next=new Set(tset);for(const t of ss)next.delete(t);next.add(j);
     used++;dfs(q+1n,next,n,d,[...row,q]);if(aborted)return;
   }if(!used)empty++;
 }
 dfs(2n**24n-1n,tips,initialNumer,initialDenom,seed.map(BigInt));return {nodes,over,empty,aborted,counts,survivors,budgetPruned,maxWidth};
}

const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),"utf8"));const graph=fastGraph(read("../../all-depth-regular-pool/large-tips/pool-56.json").labels),seeds=JSON.parse(JSON.stringify(seed.kept));for(const z of read("abundance-confirmed.json")){const actual=seeds.map((s,i)=>{const q=lowBudgetSearch(graph,s,z.support,z.inputs,z.height,500000);assert(!q.aborted&&!q.survivors.length);return [i,q.nodes,q.over,q.empty,q.budgetPruned,q.maxWidth,q.aborted,q.survivors.length]});assert.deepEqual(actual,z.rows);console.log(z.support,z.height,actual.reduce((s,r)=>s+r[1],0))}
