"use strict";
function auditCase6(model,receipt){
 const r=receipt.results.find(r=>r.i===6),{data}=model,{p,U,F,budget}=r,t=r.phaseResults[0],sum=a=>a.reduce((s,x)=>s+x,0),prod=a=>a.reduce((s,x)=>s*x,1),assert=(x,m)=>{if(!x)throw Error(m)},safe=x=>{assert(Number.isSafeInteger(x),"unsafe");return x};
 const S=Array.from({length:64},(_,s)=>U.filter((_,i)=>s&(1<<i))),edges=S.map((a,s)=>a.length===2?s:0).filter(Boolean),higher=S.map((a,s)=>a.length>=3?s:0).filter(Boolean),groups=higher.filter(s=>S[s].length!==3||s<(63^s)),T=U.filter(q=>!F.includes(q)&&[7,13,19,23,29].includes(q));
 function hull(ps){const m=new Map();for(const [x,y] of ps)m.set(x,Math.max(m.get(x)??-Infinity,y));const a=[];for(const [x,y] of [...m].sort((a,b)=>a[0]-b[0])){while(a.length&&a.at(-1)[1]<=y)a.pop();a.push([x,y])}const h=[];for(const z of a){while(h.length>=2){const x=h.at(-2),y=h.at(-1);if((y[0]-x[0])*(z[1]-y[1])<(y[1]-x[1])*(z[0]-y[0]))break;h.pop()}h.push(z)}return h}
 function polygon(a,b,c){const total=Math.min(c,a+b),x=Math.max(0,total-b),y=Math.min(a,total);return hull([[x,total-x],[y,total-y]])}
 const P={};for(const s of [...edges,...higher]){const a=S[s],key=a.join(","),free=a.filter(q=>F.includes(q)),d=prod(free),mask=a.reduce((z,q,i)=>z+(F.includes(q)?1<<i:0),0),m=data.R[key].slice(),pieces=[];if(free.length)for(const z of data.known[key]??[]){const i=+(z.mode===3);m[i]--;assert(m[i]>=0,"known");if(z.exact)pieces.push(hull(z.exact[0][mask-1][1].map(v=>v.slice(0,2))));else{const v=a.length===2?(free.length===2?z.full[0]:z.partial[free[0]][0]):z.phases[0][mask-1].slice(1);pieces.push(polygon(Math.min(d,v[0]),Math.min(d,v[1]),Math.min((i?1:2)*d,v[2])));}}let shape=polygon((m[0]+m[1])*d,(m[0]+m[1])*d,(2*m[0]+m[1])*d);for(const x of pieces)shape=hull(x.flatMap(a=>shape.map(b=>[a[0]+b[0],a[1]+b[1]])));P[s]=shape;}
 const v=edges.map(e=>P[e]),count=prod(v.map(a=>a.length)),missing=42-budget,matchings=Array.from({length:64},()=>[]);
 // Explicitly enumerate all disjoint edge subsets; their monomials are independent of grid.
 function walk(i,mask,list){for(let k=i;k<edges.length;k++)if(!(mask&edges[k]))walk(k+1,mask|edges[k],[...list,k]);for(let W=0;W<64;W++)if((W&mask)===mask)matchings[W].push({list,rest:W^mask,sign:list.length%2?-1:1});}walk(0,0,[]);
 const out=[];
 for(const expected of Object.values(t.values)){
   const l=expected.l,G=[0,1].map(h=>S.map(a=>prod(a.map(q=>(F.includes(q)?q*q-data.singletonLoss[[p,q].join(",")][h]:q)-(l[T.indexOf(q)]===h+1?1:0)))));assert(G[0][63]+G[1][63]===expected.N,"grid");
   let low=Infinity,penalized=Infinity;const Q=[new Float64Array(64),new Float64Array(64)],dp=new Float64Array(missing+1);
   for(let idx=count-1;idx>=0;idx--){let x=idx;const a=[];for(let i=0;i<15;i++){a.push(v[i][x%v[i].length]);x=Math.floor(x/v[i].length)}
     for(let h=0;h<2;h++)for(let W=0;W<64;W++){let z=0;for(const m of matchings[W]){let b=m.sign*G[h][m.rest];for(const i of m.list)b*=a[i][h];z+=b}Q[h][W]=safe(z);}
     dp.fill(Infinity);dp[0]=0;let all=0;
     for(const s of groups){const w=63^s,weight=(a,t)=>a[0]*Q[0][t]+a[1]*Q[1][t];let one=0,two=0;
       for(const a of P[s])one=Math.max(one,weight(a,w));
       if(S[s].length===3){for(const b of P[w])one=Math.max(one,weight(b,s));for(const a of P[s])for(const b of P[w])two=Math.max(two,weight(a,w)+weight(b,s)-a[0]*b[0]-a[1]*b[1]);const best=Math.max(one,two);for(let u=missing;u>0;u--)dp[u]=Math.min(dp[u],dp[u-1]+best-one,u>=2?dp[u-2]+best:Infinity);all+=best;}
       else{for(let u=missing;u>0;u--)dp[u]=Math.min(dp[u],dp[u-1]+one);all+=one;}
     }
     const val=safe(Q[0][63]+Q[1][63]-all+dp[missing]),pen=safe(sum(a.map((z,i)=>t.lambda[i]*(z[0]+z[1]))));low=Math.min(low,val);penalized=Math.min(penalized,safe(val+pen));
   }
   assert(low===expected.base&&penalized===expected.penalized&&count===expected.endpoints,"independent mismatch");out.push({loss:l,unpenalized:low,penalized,endpoints:count});
 }
 return {case:6,method:"reverse lexicographic explicit disjoint matching expansion and missing-budget DP",matchingTerms:sum(matchings.map(a=>a.length)),checkedEndpoints:sum(out.map(a=>a.endpoints)),rows:out};
}
if(require.main===module){const fs=require("fs"),path=require("path");const model=JSON.parse(fs.readFileSync(path.join(__dirname,"..","mixed-model-inputs.json"),"utf8")),receipt=JSON.parse(fs.readFileSync(path.join(__dirname,"exact-loss-receipt.json"),"utf8"));console.log(JSON.stringify(auditCase6(model,receipt),null,2));}
module.exports={auditCase6};
