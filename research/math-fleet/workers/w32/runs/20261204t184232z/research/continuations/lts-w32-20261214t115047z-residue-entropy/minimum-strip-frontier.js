function frontier(input){
const mod=(x,p)=>(x%p+p)%p,N=([x,y],[u,v]=[0,0])=>(x-u)**2-(x-u)*(y-v)+(y-v)**2;
function primes(L){let a=L,out=[];for(let p=2;p*p<=a;p++)if(a%p===0){out.push(p);while(a%p===0)a/=p}if(a>1)out.push(a);return out}
function minimal(W,p,roots){
 let par=Array.from({length:2*p},(_,i)=>i);const root=i=>{while(par[i]!==i){par[i]=par[par[i]];i=par[i]}return i};for(let [x,y] of W)par[root(mod(x+roots[0]*y,p))]=root(p+mod(x+roots[1]*y,p));
 let cs=new Map;for(let i=0;i<2*p;i++){let a=root(i);if(!cs.has(a))cs.set(a,[[],[]]);cs.get(a)[+(i>=p)].push(i%p)}
 let isoL=[],isoR=[],active=[];for(let [a,b] of cs.values()){if(!a.length)isoR.push(...b);else if(!b.length)isoL.push(...a);else active.push([a,b])}
 let lTot=p-isoL.length,rTot=p-isoR.length,dp=Array(lTot+1).fill(0n);dp[0]=1n;let history=[dp],maxL=0;
 for(let [a,b] of active){let next=dp.slice();for(let l=0;l<=maxL;l++)if(dp[l])next[l+a.length]|=dp[l]<<BigInt(b.length);dp=next;history.push(dp);maxL+=a.length}
 let best=null;
 for(let l=0;l<=lTot;l++)if(dp[l])for(let r=0;r<=rTot;r++)if((dp[l]>>BigInt(r))&1n){
  let q=Math.max(1,l,rTot-r),upper=Math.min(p-1,l+isoL.length,p-r);
  if(q<=upper&&(!best||q<best.q))best={q,l,r};
 }
 if(!best)return null;
 let {q,l,r}=best,S=isoL.slice(0,q-l),nonT=isoR.slice(0,p-q-r);
 for(let i=active.length-1;i>=0;i--){let [a,b]=active[i];if((history[i][l]>>BigInt(r))&1n)continue;S.push(...a);nonT.push(...b);l-=a.length;r-=b.length}
 if(l||r)throw Error("backtrack");let e=new Set(nonT),T=Array.from({length:p},(_,i)=>i).filter(i=>!e.has(i)),s=new Set(S),t=new Set(T);
 if(S.length!==q||T.length!==q||W.some(([x,y])=>s.has(mod(x+roots[0]*y,p))===t.has(mod(x+roots[1]*y,p))))throw Error("fit");
 return {q,S:S.sort((a,b)=>a-b),T,components:active.map(([a,b])=>[a.length,b.length]),isolates:[isoL.length,isoR.length]}
}
function bfsMin(W,p,roots){
 let adj=Array.from({length:2*p},()=>[]);for(let [x,y] of W){let u=mod(x+roots[0]*y,p),v=p+mod(x+roots[1]*y,p);adj[u].push(v);adj[v].push(u)}
 let seen=new Uint8Array(2*p),comp=[],il=0,ir=0;
 for(let j=0;j<2*p;j++){if(seen[j])continue;if(!adj[j].length){seen[j]=1;if(j<p)il++;else ir++;continue}let stack=[j],l=0,r=0;seen[j]=1;while(stack.length){let u=stack.pop();if(u<p)l++;else r++;for(let v of adj[u])if(!seen[v]){seen[v]=1;stack.push(v)}}comp.push([l,r])}
 let states=new Set([0]);const stride=p+1;for(let [l,r] of comp){let next=new Set;for(let t of states){next.add(t+l*stride);next.add(t+r)}states=next}
 let qmin=p;for(let t of states){let l=Math.floor(t/stride),r=t%stride,q=Math.max(1,l,r);if(q<=Math.min(p-1,l+il,r+ir))qmin=Math.min(qmin,q)}
 return qmin===p?null:qmin
}
let rows=[],total={primeCases:0,feasible:0,impossible:0,minimaReplayed:0,oldWidthsReduced:0,activeEdgeChecks:0};
for(let row of input.rows){
 let W=row.A.concat(row.B),labels=new Map;for(let a of row.A)for(let b of row.B){let L=N(a,b);labels.set(L,(labels.get(L)||0)+1)}
 if(labels.size!==row.K)throw Error("palette");let activePrimes=[...new Set([...labels.keys()].flatMap(primes).filter(p=>p%3===1))].sort((a,b)=>a-b),fits=[],impossible=[],old=[];
 for(let p of activePrimes){
  let roots=Array.from({length:p},(_,r)=>r).filter(r=>(r*r+r+1)%p===0);if(roots.length!==2)throw Error("split");
  let m=minimal(W,p,roots),independent=bfsMin(W,p,roots);total.primeCases++;total.minimaReplayed++;
  if((m?.q??null)!==independent)throw Error("min mismatch");
  if(!m){total.impossible++;impossible.push(p);continue}
  total.feasible++;let active=[...labels.keys()].filter(L=>L%p===0),edges=active.reduce((a,L)=>a+labels.get(L),0);if(edges<1)throw Error("inactive");total.activeEdgeChecks+=edges;
  let idx=row.ps.indexOf(p);if(idx>=0){if(m.q>row.qs[idx])throw Error("old feasible");if(m.q<row.qs[idx])total.oldWidthsReduced++;old.push({p,old:row.qs[idx],min:m.q})}
  fits.push({p,roots,q:m.q,S:m.S,T:m.T,componentCount:m.components.length,isolates:m.isolates,activeLabels:active.length,activeEdges:edges});
 }
 if(old.length!==row.ps.length)throw Error("lost old");
 let prod=fits.reduce((a,x)=>a*BigInt(x.p),1n),weighted=fits.reduce((a,x)=>a+Math.log(x.p)/x.p,0),oldWeighted=row.ps.reduce((a,p)=>a+Math.log(p)/p,0);
 let thresholds=[1,2,3,4,6,8,12,16,24,32,48,64,96,128,192,216].map(q=>{let z=fits.filter(x=>x.q<=q);return {q,primes:z.length,logProduct:z.reduce((a,x)=>a+Math.log(x.p),0),weightedMass:z.reduce((a,x)=>a+Math.log(x.p)/x.p,0)}});
 rows.push({si:row.si,n:row.n,K:row.K,R2:row.actualR2,activePrimeCount:activePrimes.length,feasibleCount:fits.length,impossible,old,weightedMass:weighted,oldWeightedMass:oldWeighted,product:prod.toString(),subperiod:prod>BigInt(4*row.actualR2),thresholds,fits});
}
return {classification:"RESEARCH_ONLY",total,rows};
}
console.log(JSON.stringify(frontier(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
