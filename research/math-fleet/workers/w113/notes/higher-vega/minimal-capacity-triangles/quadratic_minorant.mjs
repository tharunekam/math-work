export function negativePartPSD(g) {
 const a=g.map((row,i)=>row.map((x,j)=>i===j||x<0n?x:0n));
 let prior=1n;
 for(let k=0;k<a.length;k++){
   const p=a[k][k];
   if(p<0n) return false;
   if(p===0n){if(a[k].slice(k+1).some(t=>t!==0n))return false;continue;}
   for(let i=k+1;i<a.length;i++)for(let j=i;j<a.length;j++){
     const num=p*a[i][j]-a[i][k]*a[j][k];
     if(num%prior)throw Error('inexact Bareiss step');
     a[i][j]=a[j][i]=num/prior;
   }
   prior=p;
 }
 return true;
}
export function physicalPentagon(adj,sites,v,ignoreMass=false){
 const S=v.reduce((s,x)=>s+x,0), occupied=sites.reduce((m,i,k)=>m|(v[k]?1<<i:0),0);
 const classes=new Map();
 for(let k=0;k<sites.length;k++)if(v[k]){
   const N=adj[sites[k]]&occupied;
   if(!classes.has(N))classes.set(N,{site:sites[k],mass:0});
   classes.get(N).mass+=v[k];
 }
 if(classes.size!==5)return false;
 const reps=[...classes.values()];
 return reps.every(({site,mass})=>(ignoreMass||5*mass===S)&&reps.reduce((z,b)=>z+(adj[site]>>b.site&1),0)===2);
}
