function crossSignExperiment(){
 const M=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],C=([x,y])=>[x,-y],A=([x,y],[u,v])=>[x+u,y+v],D=([x,y],[u,v])=>[x-u,y-v],N=([x,y])=>x*x+y*y,scale=(a,k)=>a.map(x=>x*k),gcd=(a,b)=>b?gcd(b,a%b):a,key=a=>a.join(","),assert=(x,m)=>{if(!x)throw Error(m)},mod=(a,b)=>(a%b+b)%b,round=(a,b)=>a<0n?-((-a+b/2n)/b):(a+b/2n)/b;
 const exactDiv=(a,b)=>{let t=M(a,C(b)),n=N(b);assert(t.every(x=>x%n===0n),"nonintegral Gaussian division");return t.map(x=>x/n)};
 const P=(a,n)=>{let r=[1n,0n];while(n--)r=M(r,a);return r},primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101].map(BigInt),ds0=[[2n,1n],[3n,2n],[4n,1n],[5n,2n]];
 let cases=[];
 for(const r of [1,2,3,4])for(const separated of [false,true]){
   const ds=ds0.slice(0,r),ps=ds.map(N),Q=ps.reduce((a,b)=>a*b,1n),T=Q*(separated?primes.reduce((a,b)=>a*b,1n):2n),beta=[1n,T],betac=C(beta),q=N(beta),W=Q*q,S=W*W,all=ds.concat([beta]);
   assert(gcd(Q,q)===1n&&q%2n===1n,"coprime odd buffers");
   if(separated)assert(primes.every(p=>q%p!==0n),"separation");
   const m=2**r,base=[[1n,0n],[2n,0n],[3n,0n],[0n,1n]],designated=[0,3],factor=h=>h.reduce((z,x,j)=>M(z,M(P(all[j],x),P(C(all[j]),2-x))),[1n,0n]),hlist=Array.from({length:m},(_,i)=>Array.from({length:r},(_,j)=>2*((i>>j)&1)).concat([1])),k0=Array(r).fill(1).concat([0]),k1=Array(r).fill(1).concat([2]),extraA=Array(r+1).fill(0),extraB=Array(r+1).fill(2),g0=factor(k0),g1=factor(k1),Acore=hlist.flatMap(h=>base.map(a=>M(factor(h),a))),AA=Acore.concat([factor(extraA)]),Bextra=factor(extraB),unit=b=>gcd(N(b),W)===1n;
   assert(base.every(unit),"A units");
   const allCandidates=[];
   for(let i=0;i<m;i++)for(const j of designated){
      const h=hlist[i],a=base[j],U=h.slice(0,r).reduce((z,x,l)=>M(z,x===2?ds[l]:C(ds[l])),[1n,0n]),w=M(M([0n,2n*(T/Q)],M(U,U)),a),res=mod(-(w[0]+T*w[1])*((q+1n)/2n),q),z=[round(res,q),round(-T*res,q)],b0=D([res,0n],M(beta,z)),b1=exactDiv(A(M(betac,b0),w),beta),pin=M(factor(h),a),cand=[];
      for(let x=-9;x<=9;x++)for(let y=-9;y<=9;y++){
         const v=[BigInt(x),BigInt(y)],b=A(b0,M(beta,v)),bp=A(b1,M(betac,v));
         if(!unit(b)||!unit(bp)||N(b)===N(bp))continue;
         const z0=M(g0,b),z1=M(g1,bp),L=N(A(pin,z0));
         assert(L===N(A(pin,z1)),"rotation collision");
         assert(M(beta,A(pin,z0)).every((v,i)=>v===M(betac,A(pin,z1))[i]),"exact half-angle rotation");
         cand.push({b,bp,z0,z1,L,cap:N(b)>N(bp)?N(b):N(bp),v});
      }
      cand.sort((a,b)=>a.cap<b.cap?-1:a.cap>b.cap?1:0);
      assert(cand.length>0,"no candidate");
      allCandidates.push({i,j,pin,cand});
   }
   const used0=new Set(),used1=new Set(),chosen=[];
   for(const row of allCandidates){
     const v=row.cand.find(c=>!used0.has(key(c.b))&&!used1.has(key(c.bp)));
     assert(v,"candidate matching failed");used0.add(key(v.b));used1.add(key(v.bp));chosen.push(v);
   }
   const X=chosen.reduce((a,b)=>a>b.cap?a:b.cap,9n);
   function summarize(pairs,control=false){
      const B0=pairs.map(c=>c.z0),B1=pairs.map(c=>c.z1),BB=B0.concat(B1,[Bextra]),aSet=new Set(AA.map(key)),bSet=new Set(BB.map(key));
      assert(aSet.size===AA.length&&bSet.size===BB.length&&AA.length===BB.length,"balanced distinctness");
      assert(BB.every(b=>!aSet.has(key(scale(b,-1n)))),"disjointness");
      const pal=new Set(),core=new Set(),pinRows=[],gaps=new Map();let G=0n,Gcore=0n,edgeChecks=0,maximum=0;
      for(let i=0;i<AA.length;i++){
        const row=new Map();
        for(let j=0;j<BB.length;j++){
          const L=N(A(AA[i],BB[j]));assert(L>0n,"positive norm");pal.add(L);G=gcd(G,L);row.set(L,(row.get(L)||0)+1);edgeChecks++;
          if(i<Acore.length&&j<BB.length-1){core.add(L);Gcore=gcd(Gcore,L);assert(L%W===0n&&gcd(L/W,W)===1n,"exact constant-gap valuation");}
        }
        maximum=Math.max(maximum,...row.values());pinRows.push(row.size);
      }
      assert(G===1n&&Gcore===W,"primitive augmentation");
      assert(gcd(N(A(AA[AA.length-1],Bextra)),W)===1n,"all-extreme unit pair");
      let witnesses=0;for(let i=0;i<pairs.length;i++){
        let c=pairs[i],row=allCandidates[i];if(N(A(row.pin,c.z0))===N(A(row.pin,c.z1))&&N(c.b)!==N(c.bp))witnesses++;
        assert(unit(c.b)&&unit(c.bp)&&N(c.b)<=X&&N(c.bp)<=X,"same-cap units");
      }
      if(!control)assert(witnesses===pairs.length,"all designated cross-radius witnesses");
      const actualX=pairs.reduce((x,c)=>{let u=N(c.b),v=N(c.bp);return u>x?(u>v?u:v):(v>x?v:x)},9n);
      return {n:AA.length,K:pal.size,coreK:core.size,coreGcd:String(Gcore),gcd:String(G),witnesses,edgeChecks,maximum,actualX:String(actualX),radiusRatioSquared:[String(actualX),String(S)],pinMinimum:Math.min(...pinRows),pinMaximum:Math.max(...pinRows)};
   }
   const baseline=summarize(chosen);
   const vals=c=>AA.flatMap(a=>[N(A(a,c.z0)),N(A(a,c.z1))]),counts=new Map(),inc=L=>counts.set(L,(counts.get(L)||0)+1),dec=L=>{const z=counts.get(L);if(z===1)counts.delete(L);else counts.set(L,z-1)};
   for(const a of AA)inc(N(A(a,Bextra)));for(const c of chosen)for(const L of vals(c))inc(L);
   let accepted=0,eligible=0;
   for(let pass=0;pass<2;pass++)for(let i=0;i<chosen.length;i++){
      let prev=chosen[i],best=prev,bestK=counts.size;used0.delete(key(prev.b));used1.delete(key(prev.bp));for(const L of vals(prev))dec(L);
      for(const cand of allCandidates[i].cand){
        if(cand.cap>X)break;if(used0.has(key(cand.b))||used1.has(key(cand.bp)))continue;eligible++;
        const labels=vals(cand),extra=new Set(labels.filter(L=>!counts.has(L))).size,k=counts.size+extra;
        if(k<bestK){bestK=k;best=cand;}
      }
      if(best!==prev)accepted++;chosen[i]=best;for(const L of vals(best))inc(L);used0.add(key(best.b));used1.add(key(best.bp));
   }
   const optimized=summarize(chosen);assert(optimized.K===counts.size&&optimized.K<=baseline.K,"full optimized palette check");
   // A nearby equal-cap control with the same A and B0 but no prescribed equality at its designated pin.
   const ctrl=[],used=new Set();
   for(let i=0;i<chosen.length;i++){
      const c=chosen[i],row=allCandidates[i];let bp=null;
      for(let j=1;j<=30&&!bp;j++)for(const v of [[j,0],[-j,0],[0,j],[0,-j],[j,j],[-j,-j],[j,-j],[-j,j]]){
         const b=A(c.bp,v.map(BigInt));if(N(b)<=X&&unit(b)&&!used.has(key(b))&&N(A(row.pin,M(g1,b)))!==N(A(row.pin,c.z0))){bp=b;break}
      }
      if(!bp)throw Error("control search");used.add(key(bp));ctrl.push({...c,bp,z1:M(g1,bp)});
   }
   const control=summarize(ctrl,true);
   const enc=arr=>arr.map(c=>({b:c.b.map(String),bp:c.bp.map(String)}));
   cases.push({r,separated,Q:String(Q),T:String(T),q:String(q),W:String(W),S:String(S),radiusCap:String(X),baseline,optimized,control,accepted,eligible,
       alpha:ds.map(z=>z.map(String)),beta:beta.map(String),Acore:base.map(z=>z.map(String)),hlist,k0,k1,extraA,extraB,pairOrder:allCandidates.map(({i,j})=>[i,j]),pairs:enc(chosen),controlPairs:enc(ctrl)});
 }
 return {cases};
}
console.log(JSON.stringify(crossSignExperiment(),null,2));
