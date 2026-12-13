console.log(JSON.stringify((function regression(){
 const check=(x,m)=>{if(!x)throw Error(m)}, gcd=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b]}return a};
 const R=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);check(d>0n,"denominator");let g=gcd(n,d);return [n/g,d/g]}, add=(a,b)=>R(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)), mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]),div=(a,b)=>R(a[0]*b[1]*(b[0]<0n?-1n:1n),a[1]*(b[0]<0n?-b[0]:b[0])),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>le(a,b)&&le(b,a),max=(a,b)=>le(a,b)?b:a,min=(a,b)=>le(a,b)?a:b,sum=a=>a.reduce(add,R(0)),sq=a=>mul(a,a),mod=(x,q)=>((x%q)+q)%q;
 const T={scenarios:0,guarded:0,stress:0,leaves:0,guarded_leaves:0,active_nodes:0,stopped_nodes:0,drift_checks:0,variance_checks:0,increment_checks:0,polynomial_mgf_checks:0,stopped_telescoping_checks:0,crossing_families:0,guarded_crossings:0,terminal_centering_checks:0,zero_mass_nodes:0};
 const eta=R(1,8),qs=[7,11,13],q0=qs[0],fib=[0,1],cat=[1];for(let i=2;i<13;i++)fib.push(fib[i-1]+fib[i-2]);for(let i=0;i<4;i++)cat.push(cat[i]*(4*i+2)/(i+2));
 for(let s=0;s<16;s++){
  const K=1+s%3, guarded=s<8, fam=[];
  for(let i=0;i<K;i++){
   const offset=(s*7+i*3)%29,h=(s+i)%4===0?null:fib[2+(s+i)%9]+cat[1+i%3]-offset, arr=[];
   for(let t=1;t<=3;t++)for(let k=2;k<=11;k++){let z=fib[k]+cat[t]-offset;if(z!==h)arr.push({z,w:BigInt(1+(k*11+t*7+s+i)%13)})}
   if(s===7&&i===0)arr.length=0;
   fam.push({h,arr});
  }
  const total=arr=>arr.reduce((a,b)=>a+b.w,0n);
  const denom=fam.reduce((a,f)=>a>total(f.arr)?a:total(f.arr),1n)*(guarded?1000000n:8n);
  let norm=R(1,denom),bs=[];
  for(const q of qs){let b=R(0);for(const f of fam){let w=Array(q).fill(0n);for(const e of f.arr)w[mod(e.z,q)]+=e.w;for(const x of w)b=max(b,mul(R(x),norm))}bs.push(b);norm=mul(norm,R(q,q-1))}
  const L=sum(bs.map((b,j)=>div(b,R(qs[j])))), V=mul(R(8),mul(eta,L)), B=div(mul(R(4),eta),R(q0)), t=div(eta,R(2)), lambda=V[0]===0n?div(R(1),B):min(div(t,mul(R(2),V)),div(R(1),B));
  const init=fam.map(f=>({arr:f.arr,A:mul(R(total(f.arr)),R(1,denom)),M:R(0),D:R(0),stopped:false}));
  if(guarded){check(le(mul(R(4*K),L),sq(eta))&&init.every(x=>le(x.A,mul(R(2),sq(eta)))),"hypothesis");T.guarded++}else T.stress++;
  T.scenarios++;let terminal=Array.from({length:K},()=>R(0)),leaves=0;
  function walk(j,norm,st){
   if(j===qs.length){leaves++;T.leaves++;if(guarded)T.guarded_leaves++;for(let i=0;i<K;i++){terminal[i]=add(terminal[i],st[i].M);if(st[i].stopped){T.crossing_families++;if(guarded){T.guarded_crossings++;check(le(t,st[i].M),"guarded crossing threshold")}}}return}
   const q=qs[j],H=new Set(fam.filter(f=>f.h!==null).map(f=>mod(f.h,q))),r=H.size,allowed=Array.from({length:q},(_,b)=>b).filter(b=>!H.has(b)),N=R(allowed.length),nn=mul(norm,R(q,q-1)),v=div(mul(R(8),mul(eta,bs[j])),R(q));check(2*K<=q,"digit guard");
   const alternatives=st.map((x,i)=>{
    if(x.stopped){T.stopped_nodes++;return allowed.map(()=>x)}
    T.active_nodes++;check(le(x.A,eta),"pre-crossing mass");if(x.A[0]===0n)T.zero_mass_nodes++;
    let buckets=Array.from({length:q},()=>R(0));for(const e of x.arr)buckets[mod(e.z,q)]=add(buckets[mod(e.z,q)],mul(R(e.w),norm));check(eq(sum(buckets),x.A)&&buckets.every(b=>le(b,bs[j])),"absolute bucket guard");
    const rows=allowed.map(b=>{let arr=x.arr.filter(e=>mod(e.z,q)!==b);return {arr,A:mul(R(total(arr)),nn)}}),mean=div(sum(rows.map(y=>y.A)),N),drift=sub(mean,x.A),AH=sum([...H].map(b=>buckets[b])),formula=div(sub(mul(R(q),AH),mul(R(r),x.A)),R((q-1)*(q-r)));
    check(eq(drift,formula)&&le(drift,div(mul(R(4*K),bs[j]),R(q))),"drift");T.drift_checks++;
    const ds=rows.map(y=>sub(y.A,mean)),varr=div(sum(ds.map(sq)),N);check(eq(sum(ds),R(0))&&le(varr,v),"variance");T.variance_checks++;
    let pol=R(0);for(const d of ds){check(le(d,div(mul(R(4),eta),R(q)))&&le(mul(lambda,d),R(1)),"one-sided bound");T.increment_checks++;const ld=mul(lambda,d);pol=add(pol,add(add(R(1),ld),sq(ld)))}
    check(le(div(pol,N),add(R(1),mul(sq(lambda),v))),"polynomial conditional mgf");T.polynomial_mgf_checks++;
    return rows.map((y,k)=>{let M=add(x.M,ds[k]),D=add(x.D,drift);check(eq(M,sub(sub(y.A,init[i].A),D)),"stopped telescoping");T.stopped_telescoping_checks++;return {...y,M,D,stopped:!le(y.A,eta)}});
   });
   for(let k=0;k<allowed.length;k++)walk(j+1,nn,alternatives.map(a=>a[k]));
  }
  walk(0,R(1,denom),init);for(const x of terminal){check(eq(x,R(0)),"terminal exact centering");T.terminal_centering_checks++}
 }
 return T;
})(),null,2));
