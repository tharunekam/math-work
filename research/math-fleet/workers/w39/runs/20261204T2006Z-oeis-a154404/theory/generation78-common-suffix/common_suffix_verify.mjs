const regression = function regression(){
 const assert=(x,s)=>{if(!x)throw Error(s)};
 const mod=(a,p)=>((a%p)+p)%p;
 const totals={scenarios:0,families:0,nodes:0,family_nodes:0,children:0,direct_entry_checks:0,drift_identities:0,variance_bounds:0,zero_mean_checks:0,zero_mass_nodes:0,duplicate_forbidden_nodes:0,crt_checks:0};
 const fib=[0,1];for(let i=2;i<13;i++)fib.push(fib[i-1]+fib[i-2]);
 const cat=[1];for(let i=0;i<4;i++)cat.push(cat[i]*(4*i+2)/(i+2));
 const gcd=(a,b)=>{while(b){let x=a%b;a=b;b=x}return Math.abs(a)};
 for(let sc=0;sc<15;sc++){
  const K=1+sc%3, qs=[7,11,13], early=5;
  const fam=[];
  for(let i=0;i<K;i++){
   const u=(sc*3+i*7)%31, a=(sc+i)%5;
   const h=(sc+i)%4===0?null:(fib[2+(sc+i)%9]+cat[1+(i%3)]-u);
   const protect=h===null?null:h;
   const digit=protect===null?a:mod(h+1+i,5)===mod(h,5)?mod(h+1,5):mod(h+1+i,5);
   const arr=[];
   for(let t=1;t<=2+(sc%2);t++)for(let s=2;s<=11;s++){
    const z=fib[s]+cat[t]-u;
    if(z!==protect)arr.push({z,w:BigInt(1+(s*13+t*7+i+sc)%17)});
   }
   if(sc===14&&i===0)arr.splice(0,arr.length);
   fam.push({h:protect,a:digit,arr});
  }
  // Force shared forbidden residue and cross-offset coincidence in some cases.
  if(K===3&&sc%2===0){fam[2].h=fam[1].h;fam[2].arr=fam[2].arr.filter(v=>v.z!==fam[2].h);if(fam[2].h!==null&&fam[2].a===mod(fam[2].h,5))fam[2].a=mod(fam[2].h+1,5)}
  const start=fam.map(f=>f.arr.filter(v=>mod(f.a-v.z,early)!==0));
  totals.scenarios++;totals.families+=K;
  function walk(j, suffix, m, live){
   if(j===qs.length)return;
   const q=qs[j], Q=BigInt(q);
   const H=new Set(fam.filter(f=>f.h!==null).map(f=>mod(f.h,q)));
   const r=H.size,R=BigInt(r), allowed=Array.from({length:q},(_,b)=>b).filter(b=>!H.has(b)), N=BigInt(allowed.length);
   assert(r<=K&&K<=q/2,"forbidden guard");
   totals.nodes++;if(r<fam.filter(f=>f.h!==null).length)totals.duplicate_forbidden_nodes++;
   for(let i=0;i<K;i++){
    totals.family_nodes++;
    const B=Array(q).fill(0n);for(const v of live[i])B[mod(v.z,q)]+=v.w;
    const W=B.reduce((a,b)=>a+b,0n), BH=[...H].reduce((a,b)=>a+B[b],0n), max=B.reduce((a,b)=>a>b?a:b,0n);
    if(W===0n)totals.zero_mass_nodes++;
    const C=allowed.map(b=>Q*(W-B[b])), sum=C.reduce((a,b)=>a+b,0n), sq=C.reduce((a,b)=>a+b*b,0n);
    const driftNumer=sum-N*(Q-1n)*W;
    assert(driftNumer===Q*BH-R*W,"drift identity");totals.drift_identities++;
    assert(Q*driftNumer<=4n*BigInt(K)*max*N*(Q-1n),"upper drift");
    const varNumer=N*sq-sum*sum;
    assert(varNumer>=0n&&Q*varNumer<=8n*max*W*N*N*(Q-1n)**2n,"conditional variance");
    totals.variance_bounds++;
    assert(C.reduce((a,c)=>a+N*c-sum,0n)===0n,"centered increment");totals.zero_mean_checks++;
   }
   for(const b of allowed){
    let k=0;while(mod(suffix+k*m,q)!==b)k++;
    const sn=suffix+k*m,mn=m*q;
    assert(mod(sn,m)===suffix&&mod(sn,q)===b,"CRT");totals.crt_checks++;totals.children++;
    const next=live.map((arr,i)=>{
     const filtered=arr.filter(v=>mod(v.z,q)!==b);
     // Check by explicitly rebuilding the combined early and suffix residue.
     let n=sn;while(mod(n,early)!==fam[i].a)n+=mn;
     const direct=fam[i].arr.filter(v=>{totals.direct_entry_checks++;return gcd(n-v.z,mn*early)===1});
     assert(filtered.length===direct.length&&filtered.every((v,k)=>v===direct[k]),"independent refilter");
     if(fam[i].h!==null)assert(gcd(n-fam[i].h,mn*early)===1,"protected unit");
     return filtered;
    });
    walk(j+1,sn,mn,next);
   }
  }
  walk(0,0,1,start);
 }
 return totals;
};
console.log(JSON.stringify(regression(),null,2));
