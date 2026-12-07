import {LP} from '../target-22526/search-price-portfolios.mjs';
import {physicalAdj} from '../capacity-price-cones/generate-price-forest.mjs';
import {fileURLToPath} from 'node:url';
export function uniformFloor(adj,sites,c,d,LP,{samples=900,seed=5,apices=null}={}){
 const n=sites.length,ids=sites.map((_,i)=>i),nb=sites.map(i=>sites.map(j=>adj[i]>>j&1));
 const V=apices||ids.map(i=>ids.map(j=>c+(i===j?d-c*n:0))),S=V.map(v=>v.reduce((a,b)=>a+b,0)),N=V.length,pairs=V.flatMap((_,i)=>V.slice(0,i+1).map((_,j)=>[i,j]));
 if(V.some(v=>v.some(x=>!Number.isSafeInteger(x)||x<0)))throw Error('bad capacities');let rng=seed;const R=()=>{rng=rng*16807%2147483647;return rng/2147483647;},cols=[],seen=new Set;
 for(let z=0;z<samples;z++){
 const order=ids.slice();for(let i=n-1;i>0;i--){const j=R()*(i+1)|0;[order[i],order[j]]=[order[j],order[i]];}
 const rank=Object.fromEntries(order.map((j,i)=>[j,i])),bias=ids.map((_,j)=>R()),mode=z%9;
 const Y=V.map((v,i)=>{let y=Array(n).fill(0),du=Array(n).fill(0),left=S[i],used=0;
 while(left){let pick=-1,best=Infinity;
 for(const j of order)if(y[j]<2*v[j]){let val=mode===0?rank[j]:mode===1?du[j]+rank[j]/(2*n):mode===2?du[j]+.6*bias[j]:mode===3?du[j]/(2+v[j])+.03*bias[j]:mode===4?du[j]+bias[j]*S[i]/6:mode===5?du[j]+bias[j]*S[i]/2:mode===6?(used<2?rank[j]:du[j]+bias[j]/3):mode===7?du[j]-v[j]/4+bias[j]*S[i]/10:du[j]+v[j]/4+bias[j]*S[i]/10;if(val<best){best=val;pick=j;}}
 if(pick<0)throw Error('unfilled');let a=Math.min(left,2*v[pick]-y[pick]);y[pick]+=a;left-=a;for(let k=0;k<n;k++)du[k]+=a*nb[k][pick];used++;}
 return y;});
 const key=Y.map(y=>y.join('.')).join('/');if(seen.has(key))continue;seen.add(key);
 const D=Y.map(y=>nb.map(row=>row.reduce((s,z,k)=>s+z*y[k],0))),M=Float64Array.from(pairs,([i,j])=>25*Y[i].reduce((s,z,k)=>s+z*D[j][k],0)/(4*S[i]*S[j]));cols.push({Y,M});}
 let active=cols.map((_,i)=>i).filter((_,i)=>i%Math.max(1,Math.floor(cols.length/22))===0),ac=new Set(active),sol=null,bound=Infinity,dual=[];
 for(let loop=0;loop<38;loop++){
 let w=LP(pairs.map((_,r)=>active.map(k=>cols[k].M[r])),pairs.map(()=>1),active.map(()=>1));if(w.s!==0)return {fail:'simplex'};bound=1/w.val;dual=Array.from(w.dual);
 if(bound<=1+1e-10){sol=Array.from(w.x).map((v,i)=>[active[i],v/w.val]).filter(x=>x[1]>1e-10);break;}
 const score=cols.map((col,k)=>ac.has(k)?[k,Infinity]:[k,col.M.reduce((s,a,r)=>s+a*w.dual[r],0)]).sort((a,b)=>a[1]-b[1]);let add=score.slice(0,9).filter(x=>x[1]<1-1e-8);if(!add.length)break;for(let [k] of add){ac.add(k);active.push(k);}
 }
 if(!sol){const ranked=pairs.map(([i,j],q)=>({i,j,dual:dual[q]||0,d:V[i].reduce((s,x,k)=>s+Math.abs(x/S[i]-V[j][k]/S[j]),0)})).filter(v=>v.i!==v.j);ranked.sort((a,b)=>(b.dual+.035)*b.d**2-(a.dual+.035)*a.d**2);return {bound,columns:cols.length,cut:[ranked[0].i,ranked[0].j]};}
 for(const den of [10000,1000000,100000000]){
 const terms=sol.map(([k,a])=>({weight:Math.round(a*den),Y:cols[k].Y})).filter(t=>t.weight),q=terms.reduce((s,t)=>s+t.weight,0);let u=0,upper=[0n,1n];
 for(const [i,j] of pairs){let v=0n;for(const t of terms){let c=0;for(let a=0;a<n;a++)for(let b=0;b<n;b++)c+=t.Y[i][a]*t.Y[j][b]*nb[a][b];v+=BigInt(t.weight)*BigInt(c);}const D=8n*BigInt(q)*BigInt(S[i])*BigInt(S[j]);if(v*upper[1]>upper[0]*D)upper=[v,D];if(50n*v>D)u++;}
 if(!u){const gcd=(a,b)=>b?gcd(b,a%b):a,g=gcd(...upper);return {n:N,terms,upper:upper.map(x=>String(x/g)),bound,columns:cols.length};}}
 return {bound,columns:cols.length,near:true};
}
export function uniformTree(adj,sites,c,d,LP,solve,{budget=125,samples=520,seed=7,maxDepth=15,prior=null}={}){
 const n=sites.length,V=sites.map((_,i)=>sites.map((__,j)=>c+(i===j?d-c*n:0))),gcd=(a,b)=>b?gcd(b,a%b):a;
 let visits=0;
 function go(V,path,old){if(old?.terms)return old;if(old?.cut)return descend(old.cut,old);if(visits++>=budget)return {pending:true};
 const F=solve(adj,sites,c,d,LP,{samples,seed,apices:V});if(F.terms)return {terms:F.terms,upper:F.upper};if(path.length>=maxDepth||!F.cut)return {pending:true};return descend(F.cut,null);
 function descend(cut,old){const [i,j]=cut,A=V[i].reduce((s,t)=>s+t,0),B=V[j].reduce((s,t)=>s+t,0),q=V[i].map((x,k)=>x*B+V[j][k]*A);if(q.some(x=>!Number.isSafeInteger(x)))throw Error('midpoint overflow');let g=q.reduce(gcd,0),m=q.map(x=>x/g),first=V.slice(),second=V.slice();first[i]=m;second[j]=m;return {cut,left:go(first,path+'0',old?.left),right:go(second,path+'1',old?.right)};}
 }return go(V,'',prior);
}
if(process.argv[1]===fileURLToPath(import.meta.url)){const [m,d,s,seed,b]=process.argv.slice(2).map(Number),adj=physicalAdj(),sites=adj.map((_,i)=>i).filter(i=>m>>i&1);const tree=uniformTree(adj,sites,1,d,LP,uniformFloor,{samples:s||850,seed:seed||7,budget:b||90});console.log(JSON.stringify({mask:m,numerator:1,denominator:d,tree}));}
