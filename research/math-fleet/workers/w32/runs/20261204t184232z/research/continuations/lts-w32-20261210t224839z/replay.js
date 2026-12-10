function replay(cases){
 const mod=(a,p)=>(a%p+p)%p,inv=(a,p)=>{for(let j=1n;j<p;j++)if(mod(a*j,p)===1n)return j;throw Error("inverse")},gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const assert=(v,m)=>{if(!v)throw Error(m)};
 let total=0,checks=0,witnessEdges=0,nonconjugateLabels=0,subperiod=0,counts=[];
 for(let c of cases){
  let F=c.F.map(f=>f.map(BigInt)),ps=c.ps.map(BigInt),Q=BigInt(c.Q),m=2**F.length,s=c.s;
  let A=[],B=[],C=[];
  for(let h=0;h<m;h++){
   let u=1n,v=0n,r=0n,M=1n;
   for(let j=0;j<F.length;j++){
    let [a,b]=F[j],p=ps[j];if(h&(1<<j))b=-b;
    [u,v]=[u*a-v*b,u*b+v*a];let rr=mod(a*inv(b,p),p);
    r+=M*mod((rr-r)*inv(M,p),p);M*=p;
   }
   const pt=(k,y)=>[u*(r+Q*BigInt(k))-v*y,v*(r+Q*BigInt(k))+u*y];
   for(let k=1;k<=2*s;k++){A.push([h,k,...pt(k,1n)])}
   for(let l=1;l<=s;l++)for(let sg of [-1,1]){
    B.push([h,l,sg,...pt(l,1n+2n*BigInt(sg))]);
    C.push([h,l,sg,...pt(2*l-(sg===-1?1:0),5n)]);
   }
  }
  for(let target of [B,C]){
   let map=new Set(),g=0n,local=new Map(),R=0n;
   let all=[...A.map(x=>x.slice(2)),...target.map(x=>x.slice(3))];
   assert(new Set(all.map(x=>x.join(","))).size===2*c.n,"disjoint");
   for(let [x,y] of all)if(x*x+y*y>R)R=x*x+y*y;
   for(let [h,k,x,y] of A)for(let [j,l,sg,u,v] of target){
    let L=x*x+y*y+u*u+v*v-2n*(x*u+y*v);
    total++;g=gcd(g,L);map.add(L);
    if(target===B){
     if(sg===1)for(let b=0;b<ps.length;b++){assert((L%ps[b]===0n)===((h&(1<<b))===(j&(1<<b))),"support");checks++}
     if(h===j){let set=local.get(L)||new Set();set.add(h);local.set(L,set);witnessEdges++}
    }
   }
   let expected=target===B?c.constructed:c.control;
   assert(map.size===expected.K&&String(g)===expected.gcd&&String(R)===expected.R,"complete replay");
   if(target===B){assert(local.size===2*s&&[...local.values()].every(x=>x.size===m),"all axes");
    for(let ax of local.values())if([...ax].some(h=>h!==0&&h!==m-1))nonconjugateLabels++;
    if(R<Q**4n)subperiod++;
    counts.push({n:c.n,K:map.size,local:local.size});
   }
  }
 }
 return {total,checks,witnessEdges,nonconjugateLabels,subperiod,counts};
}
const fs=require("node:fs"); console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
