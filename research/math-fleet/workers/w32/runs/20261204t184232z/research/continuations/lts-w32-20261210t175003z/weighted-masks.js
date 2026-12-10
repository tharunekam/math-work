function experiment(){
 const N=([x,y])=>x*x+y*y,M=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],C=([x,y])=>[x,-y],P=(a,n)=>{let b=[1n,0n];while(n--)b=M(a,b);return b},gcd=(a,b)=>b?gcd(b,a%b):a,assert=(x,m)=>{if(!x)throw Error(m)},key=z=>z.join(","),isqrt=n=>{let x=0n,y=n+1n;while(y-x>1n){let m=(x+y)/2n;if(m*m<=n)x=m;else y=m}return x};
 const deltas=[[2,1],[3,2],[4,1],[5,2],[6,1],[5,4],[7,2],[6,5]].map(z=>z.map(BigInt)), base=[[1,0],[0,1],[1,1],[1,-1],[2,0],[0,2],[2,2],[2,-2]].map(z=>z.map(BigInt));
 let state=239873,rand=n=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%n};
 const words=(r,fn)=>Array.from({length:2**r},(_,i)=>Array.from({length:r},(_,j)=>fn(i,j)));
 const gap=(a,b)=>a.map((x,j)=>Math.abs(x-b[j]));
 const allGaps=(I,J)=>new Set(I.flatMap(h=>J.map(k=>key(gap(h,k)))));
 let finiteChecks=0;
 for(let i=1;i<16;i++)for(let j=1;j<16;j++){
   const A=Array.from({length:4},(_,x)=>[x]).filter((_,x)=>(i>>x)&1),B=Array.from({length:4},(_,x)=>[x]).filter((_,x)=>(j>>x)&1);
   assert(allGaps(A,B).size>=Math.min(A.length,B.length),"1D absolute gap");finiteChecks++;
 }
 const grid=Array.from({length:9},(_,x)=>[Math.floor(x/3),x%3]);
 for(let mask=1;mask<512;mask++){
   const I=grid.filter((_,i)=>(mask>>i)&1);assert(allGaps(I,I).size>=I.length,"2D same-mask gap");finiteChecks++;
 }
 function setup(r){
   const ds=deltas.slice(0,r),ps=ds.map(N),S=ps.reduce((a,b)=>a*b*b,1n),cache=new Map();
   const factor=h=>{let k=key(h);if(!cache.has(k))cache.set(k,h.reduce((z,x,j)=>M(z,M(P(ds[j],x),P(C(ds[j]),2-x))),[1n,0n]));return cache.get(k)};
   const build=mask=>mask.flatMap(({h,bs})=>bs.map(b=>({h,b,z:M(factor(h),base[b])})));
   const check=(A,B,full=true)=>{
    const Xs=[...A,...B].flatMap(x=>x.bs).map(i=>N(base[i])),X=Xs.reduce((a,b)=>a>b?a:b,0n),U=build(A),V=build(B),seen=new Set(U.map(x=>key(x.z)));
    assert(seen.size===U.length&&new Set(V.map(x=>key(x.z))).size===V.length,"distinctness");
    assert(V.every(x=>!seen.has(key(x.z.map(y=>-y)))),"disjointness");
    const labels=new Set(),cat=new Map(),weights=new Map(),lp=new Map(),fixed=new Map();
    let G=0n,edges=0,radialRepeats=0,maxFiber=0;
    assert(Xs.every(n=>ps.every(p=>n%p!==0n)),"unit base");
    for(const a of U){
      const row=new Map(), radial=new Map(), subrows=new Map();
      for(const b of V){
        const L=(a.z[0]+b.z[0])**2n+(a.z[1]+b.z[1])**2n;assert(L>0n,"nonzero label");labels.add(L);edges++;
        if(!full)continue;
        const d=gap(a.h,b.h),dk=key(d),signed=a.h.map((x,j)=>x-b.h[j]),sk=key(signed);
        G=gcd(G,L);let dd=lp.get(L);assert(dd===undefined||dd===dk,"valuation gap decoding");lp.set(L,dk);
        for(let j=0;j<r;j++){let v=0,z=L;while(z%ps[j]===0n){v++;z/=ps[j]}assert(2-Math.min(v,2)===d[j],"actual valuation");}
        if(!cat.has(dk))cat.set(dk,new Set());cat.get(dk).add(L);
        let k=key(b.h);if(!subrows.has(k))subrows.set(k,{d,counts:new Map()});let counts=subrows.get(k).counts;counts.set(L,(counts.get(L)||0)+1);
        row.set(L,(row.get(L)||0)+1);
        let rn=N(base[b.b]),rk=L+"/"+rn;
        if(radial.has(rk)){let v=radial.get(rk);assert(b.h.every((x,j)=>x+v.h[j]===2*a.h[j]),"radial reflection index");radialRepeats++;}else radial.set(rk,b);
        let fk=a.b+","+b.b;if(!fixed.has(fk))fixed.set(fk,new Map());
        let fm=fixed.get(fk);if(fm.has(L)){let v=fm.get(L);assert(v===sk||v===key(signed.map(x=>-x))&&M(base[a.b],C(base[b.b]))[1]===0n,"fixed base-pair gap classification");}else fm.set(L,sk);
      }
      if(full){for(const c of row.values())maxFiber=Math.max(maxFiber,c);for(const {d,counts} of subrows.values()){
        let W=d.reduce((w,x,j)=>w*ps[j]**BigInt(x),1n),cap=2n*(isqrt(4n*X/W)+1n);
        for(const q of counts.values()){assert(BigInt(q)<=cap,"circle row bound");if(W>4n*X)assert(q===1,"large gap injectivity");}
      }}
    }
    if(!full)return labels.size;
    for(const a of A)for(const b of B){let dk=key(gap(a.h,b.h));weights.set(dk,Math.max(weights.get(dk)||0,Math.min(a.bs.length,b.bs.length)));}
    let weighted=0,lower=0,large=0;for(const [dk,m] of weights){let d=dk.split(",").map(Number),W=d.reduce((w,x,j)=>w*ps[j]**BigInt(x),1n),cap=2n*(isqrt(4n*X/W)+1n);
      weighted+=m;let bound=W>4n*X?m:Math.ceil(m/Number(cap));if(W>4n*X)large+=m;assert(cat.get(dk).size>=bound,"weighted actual category lower bound");lower+=bound;
    }
    assert(labels.size>=lower,"weighted sum lower bound");
    return {nA:U.length,nB:V.length,K:labels.size,categoryCount:cat.size,gcd:String(G),X:String(X),S:String(S),weighted,lower,large,edges,radialRepeats,maxFiber,primeChecks:r*edges,fixedPairCardinalities:[...fixed.entries()].map(([k,v])=>[k,v.size])};
   };
   return {check};
 }
 const results=[];
 for(const r of [2,4,6,8]){
   const {check}=setup(r),s=r/2,H=words(s,(i,j)=>2*((i>>j)&1)).map(w=>w.concat(Array(s).fill(1))),J=words(s,(i,j)=>2*((i>>j)&1)).map(w=>Array(s).fill(1).concat(w));
   for(const quota of [1,4,8]){
     const bs=Array.from({length:quota},(_,i)=>i),A=H.map(h=>({h,bs})),B=J.map(h=>({h,bs})),res=check(A,B);
     assert(res.categoryCount===1,"complementary masks constant absolute gap");
     for(const [k,count] of res.fixedPairCardinalities){let [a,b]=k.split(",").map(Number),real=M(base[a],C(base[b]))[1]===0n;assert(count===2**(r-(real?1:0)),"exact complementary fixed pair count");}
     results.push({kind:"complementary",r,quota,A,B,...res});
   }
   const T=[Array(r).fill(0),Array(r).fill(2)],used=new Set(T.map(key));
   while(T.length<2**s){let h=Array.from({length:r},()=>rand(3));if(!used.has(key(h))){used.add(key(h));T.push(h)}}
   const A=T.map((h,i)=>({h,bs:Array.from({length:2+(i%7)},(_,j)=>j)})),res=check(A,A);
   assert(res.weighted>=res.nA,"weighted same-index gap theorem");assert(res.gcd==="1","primitive sparse common-mask example");
   results.push({kind:"common-variable-quota",r,A,B:A,...res});
   if(r>=4){
     const A=H.map(h=>({h,bs:[0,1,2,3]})),B=J.map(h=>({h,bs:[0,1,2,3]}));let before=check(A,B,false),best=before,accepted=0,eligible=0;
     for(let t=0;t<240;t++){const U=rand(2)?A:B,idx=rand(U.length),j=rand(4),replacement=rand(8),q=U[idx].bs;if(q.includes(replacement))continue;eligible++;let old=q[j];q[j]=replacement;let k=check(A,B,false);if(k<best){best=k;accepted++}else q[j]=old;}
     const res=check(A,B);assert(res.K===best,"optimized palette replay");results.push({kind:"complementary-optimized",r,quota:4,before,accepted,eligible,A,B,...res});
   }
 }
 return {finiteChecks,base:base.map(z=>z.map(String)),deltas:deltas.map(z=>z.map(String)),results};
}
console.log(JSON.stringify(experiment(),null,2));
