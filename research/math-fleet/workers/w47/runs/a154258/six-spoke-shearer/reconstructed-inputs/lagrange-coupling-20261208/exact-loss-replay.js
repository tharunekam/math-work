"use strict";
function exactLossCoupling(model,pad,rows){
 const {data,orientation}=model,prod=a=>a.reduce((s,x)=>s*x,1),sum=a=>a.reduce((s,x)=>s+x,0),check=(x,m)=>{if(!x)throw Error(m)},safe=x=>{check(Number.isSafeInteger(x),"unsafe "+x);return x};
 function hull(ps){const a=[];for(const v of ps.slice().sort((a,b)=>a[0]-b[0]||b[1]-a[1])){if(a.length&&a.at(-1)[0]===v[0])continue;while(a.length&&a.at(-1)[1]<=v[1])a.pop();a.push(v);}const b=[];for(const v of a){while(b.length>1){const x=b.at(-2),y=b.at(-1);if((y[0]-x[0])*(v[1]-y[1])-(y[1]-x[1])*(v[0]-y[0])<0)break;b.pop()}b.push(v)}return b}
 function poly(a,b,c){let t=Math.min(a+b,c),l=Math.max(0,t-b),h=Math.min(t,a);return l===h?[[l,t-l]]:[[l,t-l],[h,t-h]]}
 const result=[];
 for(const r of rows){
  const {p,U,F,loss}=r, budget=30+p,selected=U.filter(q=>(p?[7,13,29]:[7,13,19,23,29]).includes(q)),T=selected.filter(q=>!F.includes(q));
  const S=Array.from({length:64},(_,s)=>U.filter((_,i)=>s&(1<<i))),events=S.map((a,s)=>a.length>=2?s:0).filter(Boolean),edges=events.filter(s=>S[s].length===2),higher=events.filter(s=>S[s].length>=3),groups=higher.filter(s=>S[s].length!==3||s<(63^s));
  const grid=l=>[0,1].map(h=>S.map(a=>prod(a.map(q=>(F.includes(q)?q*q-data.singletonLoss[[p,q].join(",")][h]:q)-(l[T.indexOf(q)]===h+1?1:0)))));
  const baseGrid=grid(loss),N=sum(baseGrid.map(g=>g[63]));check(N===r.N,"N");
  const phases=p?[[1,4],[2,5]]:[[0,3]],opts=[[0],[1],[2],[1,2]];
  function build(j,k){const P={},J={};for(const s of events){const a=S[s],key=a.join(","),free=a.filter(q=>F.includes(q)),d=prod(free),mask=a.reduce((v,q,i)=>v+(F.includes(q)?1<<i:0),0),m=data.R[key].slice(),pieces=[];let cap=0;
   function piece(z,j){if(z.exact)return hull(z.exact[j][mask-1][1].map(v=>v.slice(0,2)));const v=a.length===2?(free.length===2?z.full[j]:z.partial[free[0]][j]):z.phases[j][mask-1].slice(1);return poly(Math.min(d,v[0]),Math.min(d,v[1]),Math.min((z.mode===3?1:2)*d,v[2]));}
   if(free.length)for(const z of data.known[key]??[]){const i=+(z.mode===3);check(--m[i]>=0,"known");let x=piece(z,j);pieces.push(x);if(a.length===2){const y=piece(z,k),ind=Math.max(...x.map(v=>sum(v)))+Math.max(...y.map(v=>sum(v)));const hit=pad.find(v=>v.prime===String(z.prime)&&v.mask===mask&&v.j===j&&v.k===k);cap+=Math.min(ind,hit?.joint??ind);}}
   let shape=poly((m[0]+m[1])*d,(m[0]+m[1])*d,(2*m[0]+m[1])*d);cap+=2*(2*m[0]+m[1])*d;
   for(const x of pieces)shape=hull(shape.flatMap(a=>x.map(b=>[a[0]+b[0],a[1]+b[1]])));
   P[s]=shape;if(a.length===2)J[s]=cap;
  }return {P,J};}
  const phaseResults=[],memo=new Map();
  for(const [j,k] of phases){
   const {P,J}=build(j,k),other=build(k,j);check(JSON.stringify(P)===JSON.stringify(other.P),"phase shape");
   const mx=Object.fromEntries(events.map(s=>[s,[0,1].map(h=>Math.max(...P[s].map(v=>v[h])))])),lower=(g,w,h)=>g[h][w]-sum(events.filter(s=>(s&w)===s).map(s=>mx[s][h]*g[h][w^s]));
   let sc=[[]];for(const a of selected)sc=sc.flatMap(v=>orientation[[a,j,k].join(",")].map(b=>[...v,b]));
   function losses(z,h){let ls=[[]];for(const a of T)ls=ls.flatMap(v=>opts[z[selected.indexOf(a)][h]].map(b=>[...v,b]));return ls}
   const lossMap=new Map([[loss.join(","),loss]]);for(const z of sc)for(let h=0;h<2;h++)for(const a of losses(z,h))lossMap.set(a.join(","),a);
   const gs=[...lossMap.values()].map(grid);
   for(const g of gs)for(let w=1;w<64;w++)if(S[w].length<=4)for(let h=0;h<2;h++)check(lower(g,w,h)>0,"positivity");
   const lambda=edges.map(e=>Math.min(...gs.flatMap(g=>[0,1].map(h=>lower(g,63^e,h)))));
   const constant=safe(sum(edges.map((e,i)=>lambda[i]*J[e])));
   const vertex=edges.map(e=>P[e]),radix=vertex.map(a=>a.length),count=prod(radix);check(count===r.endpoints,"endpoints");
   const affected=edges.map(e=>S.map((_,w)=>w).filter(w=>(w&e)===e)),inc=S.map((_,w)=>edges.map((e,i)=>[e,i]).filter(([e])=>(e&(w&-w))&&(w&e)===e));
   function optimize(l){
    const G=grid(l),tag=JSON.stringify([G,P,lambda]);if(memo.has(tag))return memo.get(tag);
    const q=[new Float64Array(64),new Float64Array(64)],digits=new Int16Array(15),step=new Int8Array(15).fill(1);
    for(let h=0;h<2;h++){q[h][0]=1;for(let w=1;w<64;w++){let b=w&-w,n=G[h][b]*q[h][w^b];for(const [e,i] of inc[w])n-=vertex[i][0][h]*q[h][w^e];q[h][w]=safe(n);}}
    const gains=new Float64Array(42);let best=Infinity,base=Infinity,pen=safe(sum(edges.map((e,i)=>lambda[i]*sum(vertex[i][0]))));
    for(let idx=0;idx<count;idx++){let t=0;
     for(const s of groups){const w=63^s;check(q[0][w]>=0&&q[1][w]>=0,"complement");let one=0,two=0;for(const a of P[s])one=Math.max(one,a[0]*q[0][w]+a[1]*q[1][w]);if(S[s].length!==3){gains[t++]=one;continue;}for(const b of P[w])one=Math.max(one,b[0]*q[0][s]+b[1]*q[1][s]);for(const a of P[s])for(const b of P[w])two=Math.max(two,a[0]*q[0][w]+a[1]*q[1][w]+b[0]*q[0][s]+b[1]*q[1][s]-a[0]*b[0]-a[1]*b[1]);check(two<=2*one,"concavity");gains[t++]=one;gains[t++]=Math.max(0,two-one);}
     check(t===42,"gain");gains.sort();let v=q[0][63]+q[1][63];for(let h=0;h<budget;h++)v-=gains[41-h];safe(v);base=Math.min(base,v);best=Math.min(best,safe(v+pen));
     if(idx+1===count)break;let i=0;while(i<15&&(digits[i]+step[i]<0||digits[i]+step[i]>=radix[i])){step[i]=-step[i];i++;}check(i<15,"gray");const a=vertex[i][digits[i]];digits[i]+=step[i];const b=vertex[i][digits[i]],e=edges[i];pen=safe(pen+lambda[i]*(sum(b)-sum(a)));for(const w of affected[i])for(let h=0;h<2;h++)q[h][w]=safe(q[h][w]-(b[h]-a[h])*q[h][w^e]);
    }
    const rec={l,base,penalized:best,N:sum(G.map(g=>g[63])),endpoints:count};memo.set(tag,rec);return rec;
   }
   const values=Object.fromEntries([...lossMap].map(([key,l])=>[key,optimize(l)]));check(values[loss.join(",")].base===r.survivors[budget],"baseline mismatch "+r.i);
   let worst=Infinity,covered=0;const histogram={};for(const z of sc){let b=-Infinity;for(const a of losses(z,0))for(const c of losses(z,1)){const x=values[a.join(",")],y=values[c.join(",")];b=Math.max(b,2*x.base,2*y.base,x.penalized+y.penalized-constant);}worst=Math.min(worst,b);covered+=+(b>0);histogram[b]=(histogram[b]??0)+1;}
   phaseResults.push({j,k,lambda,J,constant,values,worst,covered,orientations:sc.length,histogram});
  }
  result.push({i:r.i,p,U,F,loss,budget,N,old:r.survivors[budget],worst:Math.min(...phaseResults.map(x=>x.worst)),all:phaseResults.every(x=>x.covered===x.orientations),uniqueEndpoints:sum([...memo.values()].map(x=>x.endpoints)),phaseResults});
 }
 return result;
}
if(require.main===module){const fs=require("fs"),path=require("path");const read=n=>fs.readFileSync(path.join(__dirname,"..",n),"utf8");const model=JSON.parse(read("mixed-model-inputs.json")),pad=JSON.parse(read("new-pair-common-residue-20261207/safe-padding.js").split("const expected=")[1].split(";\nif(JSON.stringify")[0]).rows;const rows=["02","09","11","14"].flatMap(i=>JSON.parse(read("weighted-pair-census-"+i+".json"))).filter(r=>[6,33,40,54].includes(r.i));console.log(JSON.stringify(exactLossCoupling(model,pad,rows),null,2));}
module.exports={exactLossCoupling};
