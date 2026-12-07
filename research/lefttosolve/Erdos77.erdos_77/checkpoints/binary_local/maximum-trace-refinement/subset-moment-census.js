function auditSubsetMoments(last=6){
const out=[];
for(let n=2;n<=last;n++){
 const all=(1<<n)-1, edge=[],pop=Array(all+1).fill(0),list=Array.from({length:all+1},()=>[]),r=Array(n).fill(0);
 for(let S=1;S<=all;S++)pop[S]=1+pop[S&(S-1)];
 for(let S=1;S<=all;S++)for(let u=0;u<n;u++)if(S&(1<<u))list[S].push(u);
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)edge.push([u,v]);
 let cases=0,uniform=0,regular=0,sets=0,biasedSets=0,regularSets=0,sharpVariances=0;
 for(let step=0;step<2**edge.length;step++){
  if(step){const t=31-Math.clz32(step&-step),[u,v]=edge[t];r[u]^=1<<v;r[v]^=1<<u;}
  const deg=r.map(a=>pop[a]),b=r.map((a,i)=>all^a^(1<<i)),M=r.map(a=>b.map(c=>pop[a&c])),D=Math.max(...M.flat());
  const rowDef=M.map((a,u)=>a.reduce((v,x,i)=>v+(i===u?0:D-x),0)),K=Math.max(...rowDef);
  const min=Math.min(...deg),isUni=2*min>=n-1,isReg=deg.every(d=>d===deg[0]);
  cases++;if(isUni)uniform++;if(isReg)regular++;
  for(let S=1;S<=all;S++){const U=list[S],s=U.length;sets++;
   let t=0,E=0,sq=0,gamma=0,peak=0;
   for(let u=0;u<n;u++){
    const a=pop[r[u]&S];sq+=a*a;
    if(S&(1<<u)){t+=deg[u];E+=a;peak=Math.max(peak,a);for(const v of U)if(v!==u)gamma+=D-M[u][v];}
   }
   if(sq+E+D*s*s!==s*t+D*s+gamma||gamma>s*K)throw Error('second moment');
   const delta=t*s-n*E,variance=n*sq-t*t;
   if(delta*delta>n*s*variance)throw Error('subset Cauchy inequality');
   if(isReg){regularSets++;if(rowDef.some(x=>x!==K))throw Error('regular row sum');}
   if(!isUni)continue;
   biasedSets++;
   if((n-1)*t*s-t*t>(n-1)*D*s*s)throw Error('mean anchored cap');
   if(variance>n*D*s+delta+n*gamma-D*s*s)throw Error('centered upper bound');
   if(variance===n*D*s+delta+n*gamma-D*s*s)sharpVariances++;
   const gap=min*s-n*peak;
   if(gap>n && (gap-n)**2>n*n*(D+K))throw Error('internal degree inequality');
  }
 }
 out.push({order:n,labelled_graphs:cases,regular_graphs:regular,uniform_red_weak_majority_graphs:uniform,nonempty_subsets:sets,uniform_majority_subsets:biasedSets,regular_subsets:regularSets,sharp_centered_bounds:sharpVariances});
}
return out;
}
if (require.main === module) console.log(JSON.stringify(auditSubsetMoments(Number(process.argv[2] || 6)), null, 2));
