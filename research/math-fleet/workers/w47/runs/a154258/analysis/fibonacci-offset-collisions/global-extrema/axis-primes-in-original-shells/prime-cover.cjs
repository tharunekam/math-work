function compareAxisWitnesses(maxRoot){
 const bound=(maxRoot+1)**2,composites=new Uint8Array(Math.ceil((bound+1)/16));function prime(n){return n===2||(n>=3&&n%2===1&&!(composites[Math.floor(n/16)]&(1<<((n>>1)&7))))}for(let k=3;k*k<=bound;k+=2)if(prime(k))for(let q=k*k;q<=bound;q+=2*k)composites[Math.floor(q/16)]|=1<<((q>>1)&7);
 const f=[0,1];while(f.at(-1)<=3*bound)f.push(f.at(-1)+f.at(-2));const axes=new Set(),S=new Map();
 for(let i=3;f[i]-f[i-1]<=bound;i++)for(let j=2;j<i;j++)if(f[i]-f[j]<=bound)axes.add(f[i]-f[j]);
 for(let i=3;f[i]**2-f[i-1]**2<=bound;i++)for(let j=2;j<i;j++)if(f[i]**2-f[j]**2<=bound)axes.add(f[i]**2-f[j]**2);
 for(let j=2;f[j]**2<bound;j++)for(let i=2;f[i]+f[j]**2<=bound;i++)if(f[i]%2||f[j]%2){const u=f[i]+f[j]**2;if(!S.has(u))S.set(u,[]);S.get(u).push([i,j])}
 const vals=[...S.keys()].sort((x,y)=>x-y);let covers=[],first=null,total=0,needNonaxis=0,noPrime=0,sumRequired=0,oneRoot=null,rootData=[],largestAbs=0;
 for(let m=3;m<=maxRoot;m+=2)if(prime(m)){let mp=m*m,all=0,nax=0,zero=0,rootWorst=null;const available=new Set,demands=[];
  for(const u of vals){if(u>2*m)break;const n=mp+u;if(n<=450)continue;all++;let axis=false,nr=0,ws=[];
   for(const v of vals){const p=n-v;if(p<3)break;if(!prime(p)||p===mp)continue;const d=p-mp;
     if(axes.has(Math.abs(d))){axis=true;break}nr++;ws.push([p,d,v,S.get(v)[0]])}
   if(!axis){demands.push([u,ws.map(w=>w[0])]);nax++;if(!nr)zero++;ws.forEach(w=>available.add(w[0]));if(!rootWorst||nr<rootWorst.count)rootWorst={m,n,offset:u,original:S.get(u),count:nr,alternatives:ws};if(!first)first=rootWorst}}
  if(!oneRoot||nax>oneRoot.must_use_nonaxis)oneRoot={m,total:all,must_use_nonaxis:nax,worst:rootWorst};total+=all;needNonaxis+=nax;noPrime+=zero;sumRequired+=Math.ceil(nax/14);largestAbs=Math.max(largestAbs,nax);rootData.push([m,all,nax,zero,available.size]);if(demands.length)covers.push([m,demands]);}
 return {maxRoot,first,total,needNonaxis,noPrime,sumRequired,oneRoot,rootData,covers,exit:0};
}
function optimalCover(demands){
 const n=demands.length;if(n<1||n>29)throw Error("bit window");
 const maskMap=new Map;for(const [i,[,ps]] of demands.entries()){if(!ps.length)throw Error("unsolved original");for(const p of ps)maskMap.set(p,(maskMap.get(p)||0)|(1<<i))}
 const unique=new Map();for(const [p,mask]of maskMap)if(!unique.has(mask)||unique.get(mask)>p)unique.set(mask,p);
 const masks=[...unique.keys()].filter(a=>![...unique.keys()].some(b=>a!==b&&(a&b)===a));
 const full=(1<<n)-1,opts=Array.from({length:n},(_,i)=>masks.filter(z=>z&(1<<i))),memo=new Map([[0,[0,0]]]);
 function rec(x){if(memo.has(x))return memo.get(x)[0];let pivot=-1;for(let k=0;k<n;k++)if((x&(1<<k))&&(pivot===-1||opts[k].length<opts[pivot].length))pivot=k;
  let best=n+1,chosen;const tried=new Set;for(const m of opts[pivot]){const next=x&~m;if(tried.has(next))continue;tried.add(next);const t=1+rec(next);if(t<best){best=t;chosen=m}}memo.set(x,[best,chosen]);return best}
 const min=rec(full),selected=[];let u=full;while(u){const m=memo.get(u)[1];selected.push(unique.get(m));u &= ~m}
 if(selected.length!==min||demands.some(([,ps])=>!selected.some(p=>ps.includes(p))))throw Error("constructive cover");
 const conflicts=Array.from({length:n},()=>0);for(let i=0;i<n;i++)for(const m of opts[i])conflicts[i]|=m;
 const packingMemo=new Map([[0,0]]);function dual(z){if(packingMemo.has(z))return packingMemo.get(z);let i=31-Math.clz32(z&-z);const c=Math.max(dual(z&~(1<<i)),1+dual(z&~conflicts[i]));packingMemo.set(z,c);return c}
 const pack=dual(full);let y=full,ind=[];while(y){let i=31-Math.clz32(y&-y);if(1+dual(y&~conflicts[i])===dual(y)){ind.push(i);y&=~conflicts[i]}else y&=~(1<<i)}
 if(ind.length!==pack||pack>min)throw Error("dual bound");for(let i=0;i<ind.length;i++)for(let j=i+1;j<ind.length;j++)if(demands[ind[i]][1].some(p=>demands[ind[j]][1].includes(p)))throw Error("packing certificate");
 return {compulsory:n,minimum_distinct_nonaxis_primes:min,maximum_disjoint_neighborhoods:pack,selected_primes:selected,packing_offsets:ind.map(i=>demands[i][0]),distinct_available:maskMap.size,maximal_masks:masks.length,cover_dp_states:memo.size,packing_dp_states:packingMemo.size};
}
if(require.main===module){const x=compareAxisWitnesses(20000),c=x.covers.map(([m,d])=>[m,optimalCover(d)]);const sum=c.reduce((a,[,z])=>a+z.minimum_distinct_nonaxis_primes,0);if(x.total!==368015||x.needNonaxis!==5301||sum!==3908||x.noPrime!==0)throw Error("full replay");console.log(JSON.stringify({total:x.total,compulsory:x.needNonaxis,minima:sum,first:x.first,maximum:c.reduce((a,b)=>a[1].minimum_distinct_nonaxis_primes>=b[1].minimum_distinct_nonaxis_primes?a:b),exit:0},null,2))}
