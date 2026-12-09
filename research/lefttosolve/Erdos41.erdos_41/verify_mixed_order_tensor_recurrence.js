// Exact finite regression; not an asymptotic or Lean verifier.
function regression(){
 const C={triples:0,proper:0,nonproper:0,externalNative:0,roleChecks:0,nativeProductExclusions:0,tensors:0,atoms:0,positivePairs:0,thresholds:0,plants:0,conflictRejections:0};
 const ok=(v,msg="assertion")=>{if(!v)throw Error(msg)};
 const sort=a=>[...a].sort((x,y)=>x<y?-1:x>y?1:0);
 const product=xs=>xs.reduce((a,b)=>a.flatMap(v=>b.map(x=>[...v,x])),[[]]);
 const sum=x=>x.reduce((s,t)=>s+t,0n);
 const key=a=>a.join(",");
 function check(A){A=sort(A);ok(new Set(A).size===A.length);const seen=new Set();for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){let s=A[i]+A[j]+A[k];ok(!seen.has(s),"B3");seen.add(s)}C.triples+=seen.size}
 function gaps(A){A=sort(A);const s=new Set();for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)s.add(A[j]-A[i]);return s}
 function labels(pools,mask=0,forced=new Set()){const m=new Map();let i=0;for(const a of product(pools)){if(mask&&i++%3===0&&!forced.has(key(a)))continue;let s=sum(a);ok(!m.has(s));m.set(s,a)}return m}
 function comparisons(L){const by=new Map(),s=sort(L.keys());for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++){const d=s[j]-s[i];if(!by.has(d))by.set(d,[]);by.get(d).push([...L.get(s[j]),...L.get(s[i])])}return by}
 function block(L,M,h,native,ext){const by=comparisons(L);for(const [d,rec] of by){const proper=rec.filter(a=>new Set(a).size===2*h),bad=rec.length-proper.length;C.proper+=proper.length;C.nonproper+=bad;if(h===2){ok(rec.length<=M);ok(!native.has(d)||!proper.length);ok(!ext.has(d));}else{ok(bad<=3*M*M);ok(!ext.has(d)||!bad);if(ext.has(d))C.externalNative+=proper.length}
 for(let i=0;i<2*h;i++){const freq=new Map();for(const r of proper){const a=r[i];freq.set(a,(freq.get(a)||0)+1);ok(freq.get(a)<=(h===2?1:M*M));C.roleChecks++}}
 const seen=new Set();let n=0;for(const r of proper)if(r.every(x=>!seen.has(x))){r.forEach(x=>seen.add(x));n++}ok(n*(h===2?5:36*M*M)>=proper.length);
 }return by}
 function tensor(T,Ls,bys,Ms,orders,native){T=sort(T);const K=Ls.reduce((a,l)=>a*BigInt(l.size),1n),P=Ms.reduce((a,m,i)=>a*(orders[i]===2?BigInt(m):1n),1n),R=Ms.reduce((a,m,i)=>a*BigInt(orders[i]===2?m:m**3),1n);ok(K<=P*R);const w=T.map((t,i)=>BigInt(i%5+1)),S=sum(w),Q=sum(w.map(x=>x*x));const occ=new Map();for(let i=0;i<T.length;i++)for(const row of product(Ls.map(l=>[...l.keys()]))){let k=key(row.map(v=>v+T[i]));occ.set(k,(occ.get(k)||0n)+w[i])}let off=0n;const es=[];for(let i=0;i<T.length;i++)for(let j=i+1;j<T.length;j++){let d=T[j]-T[i],r=bys.reduce((a,by)=>a*BigInt(by.get(d)?.length||0),1n);ok(r<=R);if(orders.filter(h=>h===2).length===2&&native.has(d)){ok(r===0n);C.nativeProductExclusions++}off+=w[i]*w[j]*r;es.push([i,j,r]);if(r)C.positivePairs++}const energy=sum([...occ.values()].map(x=>x*x)),B=BigInt(occ.size);ok(energy===K*Q+2n*off);ok(energy*B>=K*K*S*S);let bn=K*K,bd=B*R;if(bn>bd)bn=bd;if(bn*S*S>=2n*P*bd*Q){let wt=0n;for(const [i,j,r]of es)if(4n*r*bd>=bn*R)wt+=w[i]*w[j];ok(8n*bd*wt>=bn*S*S);C.thresholds++}C.tensors++;C.atoms+=occ.size}
 for(const [h,orders]of [[1,[3]],[1,[3,3]],[1,[3,3,3]],[2,[2,3]],[2,[2,3,3]],[3,[2,2,3]],[3,[2,2,3,3]]])for(let mult=1;mult<=(orders.length<=3?2:1);mult++){
 let i=1n;const fresh=()=>16n**i++;const old=Array.from({length:h},()=>[fresh(),fresh()]),d=sum(old.map(a=>a[1]))-sum(old.map(a=>a[0])),bs=[];
 for(const r of orders){const pools=Array.from({length:r},()=>[]),forced=new Set();for(let c=0;c<mult;c++){const neg=Array.from({length:r-1},fresh),pos=Array.from({length:r},fresh);neg.push(sum(pos)-sum(neg)-d);ok(neg.at(-1)>0n);forced.add(key(neg));forced.add(key(pos));for(let j=0;j<r;j++)pools[j].push(neg[j],pos[j])}bs.push({pools,forced})}
 const A=[...old.flat(),...bs.flatMap(b=>b.pools.flat())];check(A);const nat=gaps(A);ok(nat.has(d)===(h===1));const T=[...labels(old).keys()];
 for(let mask=0;mask<2;mask++){const Ls=[],bys=[],Ms=[];for(let j=0;j<bs.length;j++){let b=bs[j],L=labels(b.pools,mask,b.forced),M=2*mult,sites=new Set(b.pools.flat()),by=block(L,M,orders[j],nat,gaps(A.filter(x=>!sites.has(x))));ok(by.get(d)?.length>=mult);ok(by.get(d).every(r=>new Set(r).size===2*orders[j]));C.plants++;Ls.push(L);bys.push(by);Ms.push(M)}if(Ls.reduce((a,l)=>a*l.size,T.length)<=700000)tensor(T,Ls,bys,Ms,orders,nat)}
 }
 // Positive same-offset shared-site conflict, at an actual external native gap.
 {const old=[16n,16n**2n],d=old[1]-old[0],shared=16n**3n,p=[[shared],[],[]];for(let i=0;i<2;i++){let [u,v,x,y]=Array.from({length:4},(_,j)=>16n**BigInt(4+4*i+j)),z=shared+v+y-u-x-d;p[0].push(u);p[1].push(v,x);p[2].push(y,z)}const A=[...old,...p.flat()];check(A);const by=block(labels(p),4,3,gaps(A),new Set([d])),seen=new Set();for(const r of by.get(d)){if(r.some(x=>seen.has(x)))C.conflictRejections++;else r.forEach(x=>seen.add(x))}}
 // Arithmetic-only interval models test a genuinely positive graph threshold.
 for(const orders of [[3],[3,3],[2,3],[2,2,3]]){const Ls=orders.map(h=>new Map(Array.from({length:h===2?3:24},(_,i)=>[BigInt(i),[]]))),bys=Ls.map(l=>new Map(Array.from({length:l.size-1},(_,i)=>[BigInt(i+1),Array(l.size-i-1)])));tensor(Array.from({length:64},(_,i)=>BigInt(i)),Ls,bys,orders.map(()=>3),orders,new Set())}
 ok(C.externalNative>0&&C.nativeProductExclusions>0&&C.positivePairs>0&&C.thresholds>0&&C.conflictRejections>0&&C.nonproper>0);return C
}
console.log(JSON.stringify(regression()));
