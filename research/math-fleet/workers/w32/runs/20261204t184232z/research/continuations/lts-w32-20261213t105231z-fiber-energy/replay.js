function run(){
 const ck=(x,m)=>{if(!x)throw Error(m||"check")}, abs=x=>x<0n?-x:x, mod=(x,p)=>(x%p+p)%p;
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let c=a%b;a=b;b=c}return a};
 const cmp=(a,b)=>a<b?-1:a>b?1:0, norm=a=>a[0]*a[0]+a[1]*a[1], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], add=(a,b)=>[a[0]+b[0],a[1]+b[1]], scale=(a,k)=>[a[0]*k,a[1]*k], dot=(a,b)=>a[0]*b[0]+a[1]*b[1], det=(a,b)=>a[0]*b[1]-a[1]*b[0], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
 const prod=a=>a.reduce((x,y)=>x*y,1n), inv=(a,p)=>{let r=p,s=mod(a,p),x=0n,y=1n;while(s){let k=r/s;[r,s]=[s,r-k*s];[x,y]=[y,x-k*y]}ck(r===1n);return mod(x,p)},center=(x,P)=>mod(x+P/2n,P)-P/2n, byNorm=(a,b)=>cmp(norm(a),norm(b))||cmp(a[0],b[0])||cmp(a[1],b[1]), key=z=>z.join(","), same=(a,b)=>a[0]===b[0]&&a[1]===b[1];
 const POOLS=[[[2,1],[3,2],[4,1],[5,2]],[[2,1],[3,2],[28,15],[23,22],[30,11],[32,3]],[[10,1],[10,3],[8,7],[11,4],[232,215],[291,124],[310,63],[253,190]],[[100,3],[89,46],[94,35],[87,50],[93,38],[2900,1261],[2579,1830],[2720,1613],[3158,165],[2785,1498]]].map(S=>S.map(z=>z.map(BigInt)));
 const stars=[[[[2,1]],[[3,2],[4,1],[5,2],[28,15],[23,22],[30,11],[32,3]]],[[[3,2]],[[2,1],[4,1],[5,2],[28,15],[23,22],[30,11],[32,3]]],[[[2,1],[3,2]],[[4,1],[5,2],[10,1],[10,3],[8,7],[11,4],[232,215],[291,124]]],[[[4,1],[5,2]],[[2,1],[3,2],[10,1],[10,3],[8,7],[11,4],[232,215],[291,124]]]].map(S=>S.map(T=>T.map(z=>z.map(BigInt))));
 function cloud(slots,P,shift=[0n,0n]){let s=[shift];for(const v of slots){let t=[];for(const a of s)for(const b of v)t.push(add(a,b));s=t}return s.map(z=>z.map(x=>center(x,P))).filter(z=>4n*norm(z)<P*P)}
 function build(pool,kind,layout,shift){
  const ps=pool.map(norm),P=prod(ps),U=[],V=[];
  pool.forEach(([a,b],j)=>{let p=ps[j],c=P/p,x,y;
   if(kind==="legacy"){x=a*c;y=b*c}else if(kind==="unit"){let e=c*inv(c,p);x=center(a*inv(b,p)*e,P);y=center(e,P)}else{let w=p/(4n*a);if(w<1n)w=1n;x=center(a*c*w,P);y=center(b*c*w,P)}
   const rot=layout==="alternating"&&j%2===1||layout==="split"&&j>=pool.length/2;
   const u=rot?[0n,x]:[x,0n],v=rot?[y,0n]:[0n,y];U.push([u,scale(u,-1n)]);V.push([v,scale(v,-1n)]);
  });
  const off=shift?[P/7n,P/11n]:[0n,0n];let A=cloud(U,P,off).sort(byNorm),B=cloud(V,P,off).sort(byNorm),n=Math.min(A.length,B.length);return [ps,A.slice(0,n),B.slice(0,n)];
 }
 function star(qp,tp){
  const u=qp.reduce(mul,[1n,0n]),Q=norm(u),iu=[-u[1],u[0]],w=[iu[0],-iu[1]],pool=qp.concat(tp),ps=pool.map(norm),P=prod(ps),U=[],V=[];
  ck(gcd(u[0],u[1])===1n);
  pool.forEach(([a,b],j)=>{let p=ps[j],c=P/p,e=c*inv(c,p),aa,bb;
    if(j<qp.length){aa=[iu,w];bb=[[0n,0n],add(iu,w)]}
    else{let v=scale(iu,Q*a*inv(b,p)),z=scale(u,Q);aa=[v,scale(v,-1n)];bb=[z,scale(z,-1n)]}
    U.push(aa.map(z=>scale(z,e)));V.push(bb.map(z=>scale(z,e)));
  });return [ps,u,cloud(U,P),cloud(V,P)]
 }
 function census(ps,A,B){
  const n=A.length,P=prod(ps),R2=A.concat(B).reduce((r,z)=>norm(z)>r?norm(z):r,0n);
  ck(n===B.length&&new Set(A.concat(B).map(key)).size===2*n&&4n*R2<P*P,"balanced");
  for(const p of ps){let tags=[A,B].map(S=>[...new Map(S.map(z=>{let t=z.map(x=>mod(x,p));return [key(t),t]})).values()]);ck(tags.every(S=>S.length<=2));for(const a of tags[0])for(const b of tags[1])ck(!same(a,b)&&norm(sub(a,b))%p===0n,"mixed residue");for(const S of tags)if(S.length===2)ck(norm(sub(S[0],S[1]))%p!==0n)}
  let palette=new Set(),g=0n,M=A.map(a=>B.map(b=>{let l=norm(sub(a,b));ck(l>0n&&l%P===0n);palette.add(l);g=gcd(g,l);return l}));
  function one(S,V,transpose){
   let hits=new Map(),maxF=0,T=0;
   for(let i=0;i<n;i++){
    let order=Array.from({length:n},(_,j)=>[transpose?M[j][i]:M[i][j],j]);order.sort((a,b)=>cmp(a[0],b[0]));
    for(let j=0;j<n;){let k=j+1;while(k<n&&order[k][0]===order[j][0])k++;maxF=Math.max(maxF,k-j);for(let s=j;s<k;s++)for(let t=s+1;t<k;t++){
      let a=order[s][1],b=order[t][1];if(a>b)[a,b]=[b,a];let id=a*n+b;if(!hits.has(id))hits.set(id,[]);hits.get(id).push(i);T++;
    }j=k}
   }
   let maxM=0,nontriv=0,multi=0,multiQ=0,checks=0,sharp=0,weights=ps.map(()=>0);
   for(const [id,ids] of hits){
    let j=Math.floor(id/n),k=id%n,h=sub(V[k],V[j]),g0=gcd(h[0],h[1]),u=h.map(x=>x/g0),Q=1n,m=ids.length;
    ps.forEach((p,t)=>{if(h[0]%p===0n&&h[1]%p===0n){Q*=p;weights[t]+=m}});
    ck(g0%Q===0n&&norm(u)%Q===0n,"primitive norm");maxM=Math.max(maxM,m);if(Q>1n)nontriv++;if(m>1)multi++;
    let a0=S[ids[0]],ss=[];
    for(const i of ids){let a=S[i],d=sub(a,a0);ck(dot(d,u)===0n&&2n*dot(sub(a,V[j]),u)===g0*norm(u),"bisector");let num=u[0]?d[1]:-d[0],den=Q*(u[0]||u[1]);ck(num%den===0n);let s=num/den;ck(same(d,[-Q*s*u[1],Q*s*u[0]]));ss.push(s);checks++}
    ck(new Set(ss).size===m);
    if(m>1){ss.sort(cmp);let span=ss[m-1]-ss[0];ck(span*span*Q*Q*norm(u)<=4n*R2);for(const p of ps)if(Q%p!==0n)ck(new Set(ss.map(s=>mod(s,p))).size<=2);let lo=span**BigInt(2*(m-1)),hi=(P/Q)**BigInt(m-2);ck(lo>=hi);if(lo===hi)sharp++;ck((4n*R2)**BigInt(m-1)>=Q**BigInt(2*m-1)*P**BigInt(m-2));if(Q>1n)multiQ++}
   }
   ck(n*n*n<=palette.size*(n*n+2*T));
   let L=Math.log(Number(P)),r=Math.log(Number(4n*R2))/2,W=weights.reduce((v,w,i)=>v+w*Math.log(Number(ps[i])),0),tol=1e-6*(1+Math.abs(W));
   ck(W+tol>=(T/2-n*n/4)*L&&W<=T*(r-L/2)+n*(n-1)/2*L+tol&&T*(L-r)<=(n*n/4+n*(n-1)/2)*L+tol,"global weighted budget");
   return [T,hits.size,maxF,maxM,nontriv,multi,multiQ,checks,sharp,weights];
  }
  const t1=one(A,B,false),t2=one(B,A,true);
  return [n,palette.size,String(P),String(R2),String(g),t1,t2];
 }
 let out=[];
 POOLS.forEach((pool,i)=>{for(const [kind,layout,shift] of [["legacy","alternating",0],["unit","alternating",0],["quarter","split",0],["unit","split",1],["unit","axis",0]]){let [ps,A,B]=build(pool,kind,layout,shift);out.push([i,kind,layout,shift,...census(ps,A,B),[0,0,0,0]])}});
 stars.forEach(([qp,tp],i)=>{let [ps,u,U,V]=star(qp,tp),n=Math.floor(Math.min(U.length,V.length)/2);for(const kind of ["line","compact"]){
  let A=U.slice().sort(kind==="line"?(a,b)=>cmp(abs(dot(a,u)),abs(dot(b,u)))||byNorm(a,b):byNorm).slice(0,n),B=V.slice().sort(kind==="line"?(a,b)=>cmp(abs(det(a,u)),abs(det(b,u)))||byNorm(a,b):byNorm).slice(0,n);
  let a=A.filter(z=>dot(z,u)===0n),b=B.filter(z=>det(z,u)===0n),bset=new Set(b.map(key)),op=b.filter(z=>bset.has(key(scale(z,-1n)))).length/2;
  for(const x of a)for(const y of b)if(bset.has(key(scale(y,-1n))))ck(norm(sub(x,y))===norm(add(x,y)));
  out.push([i,kind,"",0,...census(ps,A,B),[a.length,b.length,op,a.length*op]]);
 }});
 return out;
}
console.log(JSON.stringify(run()));
