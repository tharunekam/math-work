function centralReplay(){
 const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],N=([a,b])=>a*a+b*b,sc=([a,b],k)=>[a*k,b*k],mod=(x,q)=>(x%q+q)%q;
 const check=(c,m)=>{if(!c)throw Error(m)},key=z=>z.join(","),unkey=s=>s.split(",").map(BigInt);
 function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a}
 function inv(a,m){let b=m,u=1n,v=0n;while(b){let k=a/b;[a,b]=[b,a-k*b];[u,v]=[v,u-k*v]}check(a===1n,"inverse");return mod(u,m)}
 function div(z,w){let v=mul(z,conj(w)),p=N(w);check(v.every(x=>x%p===0n),"division");return v.map(x=>x/p)}
 function gaussian(p){for(let a=1;a*a<=p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("norm")}
 function prod(gs){return gs.reduce(mul,[1n,0n])}
 const controlsByG={3:[[1,3,2],[0,1,2],[1,3,0]],4:[[1,3,2,0],[1,2,1,3],[0,1,3,2]],5:[[1,3,2,0,1],[2,1,3,0,1],[3,2,0,2,1]],6:[[1,3,2,0,1,2],[1,3,0,1,3,2],[0,2,1,3,0,2]]},units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
 function run(gs,H,stress=false){
  const g=gs.length,P=gs.map(N),Q=P.reduce((a,b)=>a*b,1n),U=gs.map(()=>new Set()),W=gs.map(()=>gs.map(()=>[]));
  for(let i=0;i<g;i++)for(let j=0;j<g;j++)if(i!==j){
   const gi=gs[i],gj=gs[j],ij=conj(mul(gi,gj));
   for(const h of H){
    const t=sc(ij,h),r=sc(mul(conj(gj),t),inv(P[j],P[i]));
    const f=mul(r,conj(gi)).map(x=>mod(x+P[i]/2n,P[i])-P[i]/2n);
    let u=div(f,conj(gi));if(mod(u[0]+u[1],2n))u=add(u,gi);
    const v=div(sub(mul(gj,u),t),gi);
    U[i].add(key(u));U[j].add(key(sub(gj,v)));W[i][j].push({h,u,v});
   }
  }
  const A=U.map((s,i)=>[...s].map(x=>mul(unkey(x),conj(gs[i])))),B=A.map((s,i)=>s.map(([x,y])=>[P[i]-x,-y]));
  const n=A.reduce((s,t)=>s+t.length,0);
  function label(a,b,i,j){const d=P[i]*P[j],num=Q*N(sub(sc(a,P[j]),sc(b,P[i])));check(num%(d*d)===0n,"integer label");return num/(d*d)}
  const all=new Set(),paired=new Set(),pal=gs.map(()=>gs.map(()=>null));let common=null,radius=0n,divisor=0n,integer=0;const den=new Set();
  for(let i=0;i<g;i++){
   for(const a of A[i])paired.add(label(a,sub([P[i],0n],a),i,i));
   for(const a of [...A[i],...B[i]]){const r=Q*N(a)/(P[i]*P[i]);if(r>radius)radius=r}
   for(let j=0;j<g;j++){
    const S=new Set();for(const a of A[i])for(const b of B[j]){const l=label(a,b,i,j);check(l>0n,"disjoint");S.add(l);all.add(l)}
    pal[i][j]=S;
    if(i!==j)common=common===null?new Set(S):new Set([...common].filter(l=>S.has(l)));
   }
  }
  for(const l of all){divisor=gcd(divisor,l);const q=Q/gcd(Q,l);den.add(q);if(q===1n)integer++}
  let transport=0;for(let i=0;i<g;i++)for(let j=0;j<g;j++)if(i!==j)for(const {h,u,v} of W[i][j]){
   const a=mul(u,conj(gs[i])),b=mul(v,conj(gs[j])),l=label(a,b,i,j);
   check(l===Q*h*h&&pal[i][j].has(l)&&pal[j][i].has(label(sub([P[j],0n],b),sub([P[i],0n],a),j,i)),"central witness");transport++
  }
  const row={gs:gs.map(z=>z.map(Number)),H:H.length,n,K:all.size,quotas:A.map(x=>x.length),Q:String(Q),radiusSquared:String(radius),primitiveGcd:Number(divisor),subperiod:radius<Q*Q,commonOffDiagonal:common.size,integerLabels:integer,denominatorClasses:den.size,distinctPairedLabels:paired.size,transport,edges:n*n};
  if(!stress){
   const controls=[];for(const code of [Array(g).fill(1),...controlsByG[g]]){
    const S=new Set();for(let i=0;i<g;i++)for(let j=0;j<g;j++)for(const a of A[i])for(const b of B[j]){const l=label(a,mul(units[code[j]],b),i,j);check(l>0n,"control disjoint");S.add(l)}controls.push(S.size)
   }row.controls=controls;
  }else{
   let checked=0;const selected=new Set(),perPair=[];
   for(let i=0;i<g;i++)for(let j=i+1;j<g;j++){
    check(P[i]<P[j],"stress order");const k=W[i][j][0],a=mul(k.u,conj(gs[i]));let good=0,count=0,last=-100n;
    for(const {h,u,v} of W[i][j]){
     const l=label(a,mul(v,conj(gs[j])),i,j),sec=sub(k.u,u);
     const expected=[i,j].every(t=>mul(sec,gs[t]).some(x=>x%P[t]!==0n));
     check(expected===(Q/gcd(Q,l)===P[i]*P[j])&&all.has(l),"crossed decoder");checked++;
     if(expected){good++;if(h-last>=10n){check(!selected.has(l),"distinct");selected.add(l);last=h;count++}}
    }
    check(good>=H.length-50,"packing");perPair.push({pair:[Number(P[i]),Number(P[j])],good,selected:count})
   }
   check(40*selected.size>=n,"linear lower bound");Object.assign(row,{selected:selected.size,checks:checked,perPair});
  }return row;
 }
 const cases=[];
 for(const ps of [[5,13,101],[5,13,101,109],[5,13,101,109,1009],[5,13,101,109,1009,1013],[17,29,1009,1013,10009]]){
  const gs=ps.map(gaussian),Q=gs.map(N).reduce((a,b)=>a*b,1n);
  for(const m of [3,7,11]){const H=[];for(let h=1;h<=m;h+=2)if(gcd(BigInt(h),Q)===1n)H.push(BigInt(h));if(H.length>=2)cases.push(run(gs,H))}
 }
 cases.push(run([[5,13],[17,29],[101,109],[1009,1013],[10009,10037]].map(ps=>prod(ps.map(gaussian))),[1n,3n,7n,9n,11n,19n]));
 const stress=[];
 for(const [ps,m] of [[[149,157],120],[[149,157,1009],120],[[229,1009,1013],160]]){
  const gs=ps.map(gaussian),Q=gs.map(N).reduce((a,b)=>a*b,1n),H=[];
  for(let h=1;h<2*m;h+=2)if(gcd(BigInt(h),Q)===1n)H.push(BigInt(h));
  stress.push(run(gs,H,true));
 }
 return {cases,stress,completeEdges:cases.reduce((s,r)=>s+r.edges,0),stressEdges:stress.reduce((s,r)=>s+r.edges,0)};
}
console.log(JSON.stringify(centralReplay(),null,2));
