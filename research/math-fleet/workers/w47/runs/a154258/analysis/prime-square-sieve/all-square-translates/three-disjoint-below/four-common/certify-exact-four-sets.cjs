function primeCover(m) {
 const C=m*m,H=[2,3,11,27],F=[0,1];while(F.at(-1)<=C+27)F.push(F.at(-1)+F.at(-2));
 const D=new Map;
 for(let k=0;k<4;k++)for(let t=2;F[t]**2<C+H[k];t++)for(let s=2;F[s]+F[t]**2<C+H[k];s++){
  const d=F[s]+F[t]**2-H[k];if(d%2||!(F[s]%2||F[t]%2)||C-d<3)continue;
  if(!D.has(d))D.set(d,[0,[]]);const row=D.get(d);row[0]|=1<<k;row[1].push([k,s,t])
 }
 const lim=m+2,sv=new Uint8Array(lim+1);sv.fill(1,2);for(let i=2;i*i<=lim;i++)if(sv[i])for(let j=i*i;j<=lim;j+=i)sv[j]=0;
 const pr=[];for(let i=2;i<=lim;i++)if(sv[i])pr.push(i);
 function divisor(n){for(const p of pr){if(p*p>n)break;if(n%p===0)return p}return 0}
 const avail=new Map,shared=[],singleSeen=new Set;for(const [d,[mask,coords]] of D){
  if((mask&(mask-1))===0&&singleSeen.has(mask))continue;const p=C-d,f=divisor(p);
  if(mask&(mask-1))shared.push([d,mask,f,coords]);
  if(f)continue;if(!avail.has(mask))avail.set(mask,[p,coords]);if((mask&(mask-1))===0)singleSeen.add(mask)
 }
 let best=Array(16).fill(null);best[0]=[];for(const [mask,[p]] of avail)for(let t=15;t>=0;t--){if(best[t]===null)continue;let u=t|mask;
  if(best[u]===null||best[u].length>best[t].length+1)best[u]=best[t].concat(p)}
 return {m,minimum:best[15]?.length??null,witnesses:best[15],prime_mask_examples:[...avail],shared_candidates:shared}
}
module.exports={primeCover};
if(require.main===module)console.log(JSON.stringify(primeCover(Number(process.argv[2]))));
