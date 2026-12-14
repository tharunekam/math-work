// Exact W160 point repair; original data authorship retained.
import {readFileSync} from 'node:fs';
function pointRepair(pair,sel,origins,graph,obs){
 const sum=a=>a.reduce((s,x)=>s+x,0n),check=(p,m)=>{if(!p)throw Error(m)};
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),v:[a,b].map(z=>z.split(",").map(x=>BigInt(x.trim())))}));
 const singles=[...sel.matchAll(/⟨(\d+), #\[([0-9, ]+)\]⟩/g)].map(([_,n,a])=>({n:BigInt(n),v:a.split(",").map(x=>BigInt(x.trim()))}));
 check(rows.length===524&&singles.length===485&&obs.witnesses.length===399&&graph.edges.length===41,"inputs");
 const A=Array.from({length:16},()=>Array(16).fill(0n));for(const [i,j] of graph.edges) A[i][j]=A[j][i]=1n;
 const centers=rows.map(({n,v},i)=>{let o=origins[i],t=singles[97*o[1]+o[2]];return {n:n*t.n,cap:v[0].map((a,j)=>(a+v[1][j])*t.n),h:[v[0].map(a=>a*t.n),v[1].map(a=>a*t.n),t.v.map(a=>a*n)]}});
 const score=h=>2n*sum(graph.edges.map(([i,j])=>h[i]*h[j]));
 let starts=0,moves=0,checks=0,rounded=0;const witnesses=[],unresolved=[];
 for(const w of obs.witnesses){
  const C=w.ids.map(i=>centers[i]),y=w.y.map(BigInt),n=sum(C.map((c,i)=>c.n*y[i])),cap=Array.from({length:16},(_,j)=>sum(C.map((c,i)=>c.cap[j]*y[i])));
  check(sum(cap)===n&&C.every((c,i)=>6n*c.n*y[i]===BigInt(w.physicalNumerators[i])),"point");
  let best=null;
  outer:for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
   const idx=[a,b,c],h=Array.from({length:16},(_,j)=>sum(C.map((v,i)=>v.h[idx[i]][j]*y[i])));
   starts++;check(2n*sum(h)===n&&h.every((v,i)=>v>=0n&&v<=cap[i]),"start");
   let e=score(h);check(25n*e>n*n,"original obstruction");
   let count=0;
   while(true){
    const d=A.map(row=>sum(row.map((v,i)=>v*h[i])));const fractional=h.map((v,i)=>v>0n&&v<cap[i]?i:-1).filter(i=>i>=0);
    let choice=null,delta=0n;
    const force=fractional.length>1;
    for(let i=0;i<16;i++)for(let j=0;j<16;j++){
     if(i===j||h[i]===0n||h[j]===cap[j]||force&&(!fractional.includes(i)||!fractional.includes(j)))continue;
     const t=h[i]<cap[j]-h[j]?h[i]:cap[j]-h[j],de=2n*t*(d[j]-d[i]-A[i][j]*t);
     if(de<delta||force&&de===delta&&!choice){choice=[i,j,t];delta=de}
    }
    if(!choice){check(!force,"concavity endpoint");break}
    const [i,j,t]=choice;h[i]-=t;h[j]+=t;e+=delta;moves++;count++;
    check(e===score(h),"delta");checks++;
    if(force)rounded++;
    if(!force&&25n*e<=n*n)break;
    check(count<10000,"descent cap");
   }
   check(2n*sum(h)===n&&h.every((v,i)=>v>=0n&&v<=cap[i]),"finish");
   if(!best||e<best.e)best={h:[...h],e,idx,count};
   if(25n*e<=n*n)break outer;
  }
  const rec={ids:w.ids,y:w.y,n:String(n),capacity:cap.map(String),half:best.h.map(String),score:String(best.e),start:best.idx,moves:best.count,slack:String(n*n-25n*best.e)};
  (25n*best.e<=n*n?witnesses:unresolved).push(rec);
 }
 return {points:obs.witnesses.length,repaired:witnesses.length,unresolved:unresolved.length,starts,moves,checks,rounded,witnesses,failed:unresolved};
}
function verifyPoints(pair,graph,obs,result){
 const rows=pair.split("\n").flatMap(line=>{const m=line.match(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/);if(!m)return [];return [{den:BigInt(m[1]),u:m[2].split(",").map(BigInt),v:m[3].split(",").map(BigInt)}]});
 const must=(b,m)=>{if(!b)throw Error(m)},sum=a=>a.reduce((a,b)=>a+b,0n);
 let checked=0,coordinateChecks=0,strict=0,min=null,extreme=0;
 for(const q of result.witnesses){
  const orig=obs.witnesses.find(w=>w.ids.join(",")===q.ids.join(","));
  const nums=orig.physicalNumerators.map(BigInt),S=sum(nums),n=BigInt(q.n),h=q.half.map(BigInt),p=q.capacity.map(BigInt);
  const c=q.ids.map(i=>rows[i]),D=c.reduce((a,b)=>a*b.den,1n);
  for(let j=0;j<16;j++){const z=sum(c.map((row,i)=>nums[i]*(row.u[j]+row.v[j])*(D/row.den)));must(z*n===p[j]*S*D,"capacity recompute");must(0n<=h[j]&&h[j]<=p[j],"coordinate feasibility");coordinateChecks++}
  must(sum(p)===n&&2n*sum(h)===n,"mass");
  const e=sum(graph.edges.flatMap(([i,j])=>[h[i]*h[j],h[j]*h[i]])),slack=n*n-25n*e;
  must(e===BigInt(q.score)&&slack===BigInt(q.slack)&&slack>=0n,"direct energy");
  if(h.filter((v,i)=>0n<v&&v<p[i]).length<=1)extreme++;
  if(slack>0n)strict++;
  if(!min||slack*min.den<min.num*25n*n*n)min={num:slack,den:25n*n*n,ids:q.ids};
  checked++;
 }
 return {checked,coordinateChecks,strict,extreme,minSlack:{num:String(min.num),den:String(min.den),ids:min.ids},uniformRadius: (min.num*20000n>=min.den ? "1/10000" : null)};
}
const a=process.argv.slice(2).map(p=>readFileSync(p,'utf8'));const g=JSON.parse(a[3]),o=JSON.parse(a[4]);const r=pointRepair(a[0],a[1],JSON.parse(a[2]),g,o);console.log(JSON.stringify({...r,independent:verifyPoints(a[0],g,o,r)},null,2));
