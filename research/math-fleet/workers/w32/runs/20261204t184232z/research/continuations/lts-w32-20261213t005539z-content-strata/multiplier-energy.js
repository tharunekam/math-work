function multiplierExperiment(){
 const gcd=(x,y)=>{let a=Math.abs(x),b=Math.abs(y);while(b)[a,b]=[b,a%b];return a};
 const rows=[];
 for(let r of [1,2,3,4,5,6,8,10,12,16]){
  const pts=[],hist=Array(r*r+1).fill(0);
  for(let x=-r;x<=r;x++)for(let y=-r;y<=r;y++){let n=x*x+y*y;if(n>0&&n<=r*r){pts.push([x,y,n]);hist[n]++}}
  for(let i=1;i<hist.length;i++)hist[i]+=hist[i-1];
  const C=new Map(),C0=new Set();
  for(let [x,y,s] of pts)for(let [u,v,t] of pts){let re=x*u+y*v,im=y*u-x*v,key=[s,t,re,im].join(",");C.set(key,(C.get(key)||0)+1);C0.add([s,t,re].join(","))}
  let energy=0,maxClass=0;for(let v of C.values()){energy+=v*v;maxClass=Math.max(maxClass,v)}
  let energy2=0,denominators=0;
  // One representative per unit orbit of each reduced Gaussian denominator.
  for(let x=1;x<=r;x++)for(let y=0;y<=r;y++){let D=x*x+y*y;if(D>r*r||gcd(x,y)!==1||(x+y)%2!==1)continue;denominators++;energy2+=4*hist[Math.floor(r*r/D)]**2}
  if(energy!==energy2||2*C0.size<C.size)throw Error("energy/real projection");
  rows.push({r,m:pts.length,C:C.size,C0:C0.size,energy,energy_from_reduced_denominators:energy2,denominators,maxClass,edges:pts.length**2,C_over_m2:C.size/pts.length**2})
 }
 return rows
}
console.log(JSON.stringify(multiplierExperiment(),null,2));
