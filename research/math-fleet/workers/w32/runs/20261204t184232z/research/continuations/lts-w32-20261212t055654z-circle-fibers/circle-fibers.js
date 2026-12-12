function experiment(){
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 const abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}, mod=(x,m)=>(x%m+m)%m, prod=a=>a.reduce((x,y)=>x*y,1n);
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],scale=(a,b)=>[a[0]*b,a[1]*b],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],norm=a=>a[0]*a[0]+a[1]*a[1],key=a=>a.join(","),pow=(a,m)=>{let b=[1n,0n];for(let j=0;j<m;j++)b=mul(b,a);return b};
 const inverse=(a,m)=>{let x=1n,y=0n,b=m;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}assert(a===1n,"inverse");return mod(x,m)};
 const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y),span=a=>max(a)-min(a);
 const det=(a,b,c)=>a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);
 const bit=(t,i)=>(t>>i)&1;
 const splits=p=>{for(let x=1n;x*x<p;x++)for(let y=1n;x*x+y*y<=p;y++)if(x*x+y*y===p)return[x,y];throw Error("not split prime")};
 function compact(primes,Rx,Ry){
  let words=[[1n,0n]];
  for(let p of primes){let [x,y]=splits(p);words=words.flatMap(z=>[mul(z,[x,y]),mul(z,[x,-y])])}
  const R=Rx*Ry, groups=new Map();
  for(let [x,y] of words)for(let z of [[x,y],[-y,x],[-x,-y],[y,-x]])if(mod(z[0],Ry)===0n&&mod(z[1],Rx)===0n&&gcd(z[0],Rx)===1n&&gcd(z[1],Ry)===1n){
   let r=[mod(z[0],R),mod(z[1],R)], k=key(r);
   if(!groups.has(k))groups.set(k,[]);groups.get(k).push(z);
  }
  let best=[...groups.entries()].sort((a,b)=>b[1].length-a[1].length||(a[0]<b[0]?-1:a[0]>b[0]?1:0))[0];
  assert(best,"compact empty");return best[1].sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:a[1]<b[1]?-1:a[1]>b[1]?1:0);
 }
 function setup(spec){
  const pairs=spec.pairs.map(([p,q,k])=>[BigInt(p),BigInt(q),k]),T=prod(pairs.flatMap(([p,q])=>[p,q])),g=pairs.length,H=2**g;
  const D=prod(pairs.map(([p])=>p)),R=T/D,Rx=prod(pairs.filter(z=>z[2]===0).map(z=>z[1])),Ry=R/Rx;
  const shell=spec.compact?compact(spec.compact.map(BigInt),Rx,Ry):null;
  const m=spec.m??shell.length;
  if(shell)assert(g===2&&pairs[0][2]===0&&pairs[1][2]===1&&shell.length>=m,"compact config");
  const lambdas=pairs.map(([p,q,k])=>[1n,shell?mod(D*shell[0][k],q):1n]);
  function res(t,color){
   let out=[0n,0n];
   for(let i=0;i<g;i++){
    const [p,q,k]=pairs[i],b=BigInt(bit(t,i));
    for(const [u,v] of [[p,b*lambdas[i][0]],[q,(color===0?b:1n-b)*lambdas[i][1]]]){
     const w=T/u;out[k]+=v*w*inverse(mod(w,u),u)
    }
   }
   return out.map(x=>mod(x,T))
  }
  const tagsA=Array.from({length:H},(_,t)=>res(t,0)),tagsB=Array.from({length:H},(_,t)=>res(t,1));
  function support(a,b){let d=1n,rx=1n,ry=1n;for(let i=0;i<g;i++){const [p,q,k]=pairs[i],same=bit(a,i)===bit(b,i),r=same?q:p;d*=same?p:q;if(k===0)rx*=r;else ry*=r}return[d,rx,ry]}
  const B=[],A=[],C=[];
  for(let t=0;t<H;t++){
   const a=tagsA[t],b=tagsB[t];
   const vv=sub(b,a);assert(vv.every(x=>x%D===0n),"matched D");
   let vectors;
   if(shell){vectors=shell.slice(0,m).map(z=>scale([z[0]*(bit(t,0)?-1n:1n),z[1]*(bit(t,1)?-1n:1n)],D))}
   else{const base=vv.map(x=>x/D),z=[1n,R],zb=[1n,-R];vectors=Array.from({length:m},(_,j)=>scale(mul(base,mul(pow(z,j),pow(zb,m-1-j))),D))}
   assert(new Set(vectors.map(key)).size===m,"shell size");
   assert(vectors.every(v=>norm(v)===norm(vectors[0])),"equal shell norm");
   for(let j=0;j<m;j++){
    const u=add(a,vectors[j]),x=add(a,sub(vectors[0],vectors[j])),c=add(a,sub(vectors[j],vectors[0]));
    assert(u.every((v,k)=>mod(v,T)===b[k]),"B tag");assert(x.every((v,k)=>mod(v,T)===a[k])&&c.every((v,k)=>mod(v,T)===a[k]),"A tag");
    assert(norm(sub(x,a))===norm(sub(c,a)),"matched relative radius");
    B.push({xy:u,t,j});A.push({xy:x,t,j});C.push({xy:c,t,j})
   }
  }
  return {A,B,C,T,D,R,H,m,support,tagsA,tagsB}
 }
 function analyze(A,B,S,mirror){
  let {T,H,m,support}=S,n=A.length;
  assert(n===B.length&&new Set([...A,...B].map(p=>key(p.xy))).size===2*n,"balanced disjoint");
  const all=new Set(),same=new Set(),cross=new Set(),bf=B.map(()=>new Map());let spectrumGcd=0n,edges=0,large=0,detChecks=0,pairsChecked=0,areaChecks=0,maxFiber=[0,0],largeBySide=[0,0],pinsWithLarge=[0,0],designated=[0,0],collisionPairs=0;
  function insert(M,L,b){let k=L.toString();if(!M.has(k))M.set(k,[]);M.get(k).push(b)}
  function inspect(pin,M,side){
   let pinLarge=false;
   for(let F of M.values()){
    maxFiber[side]=Math.max(maxFiber[side],F.length);collisionPairs+=F.length*(F.length-1)/2;
    if(F.length<2)continue;
    let [d,rx,ry]=side===0?support(pin.t,F[0].t):support(F[0].t,pin.t);
    assert(F.every(p=>p.t===F[0].t),"tag separation");
    for(let i=0;i<F.length;i++)for(let j=i+1;j<F.length;j++){
     let v=sub(F[j].xy,F[i].xy);assert(v.every(x=>x%T===0n),"same tag");v=v.map(x=>x/T);
     let h=gcd(v[0],v[1]);assert(h>0n&&v[0]!==0n&&v[1]!==0n,"primitive nonzero");assert((v[0]/h)%rx===0n&&(v[1]/h)%ry===0n,"primitive divisibility");pairsChecked++;
    }
    const origin=F[0].xy,st=F.map(p=>{let v=sub(p.xy,origin);assert(v[0]%(T*rx)===0n&&v[1]%(T*ry)===0n,"compressed lattice");return[v[0]/(T*rx),v[1]/(T*ry)]});
    const U=span(st.map(z=>z[0])),V=span(st.map(z=>z[1]));assert(BigInt(F.length)<=1n+min([U,V]),"projection bound");
    if(F.length<5)continue;
    large++;largeBySide[side]++;pinLarge=true;
    let found=false;
    for(let i=1;i<st.length&&!found;i++)for(let j=i+1;j<st.length&&!found;j++)for(let k=j+1;k<st.length&&!found;k++){
     let rows=[st[i],st[j],st[k]],dt=det(...rows.map(([s,t])=>[s,t,t*t])),ds=det(...rows.map(([s,t])=>[s,t,s*s]));
     assert(rx*rx*ds+ry*ry*dt===0n,"determinant identity");
     if(dt===0n)continue;
     found=true;assert(dt%(rx*rx)===0n&&ds%(ry*ry)===0n,"determinant divisibility");
     assert(27n*abs(dt)<=8n*U*V**3n&&27n*abs(ds)<=8n*U**3n*V,"sharp rectangle determinant bound");detChecks++;
     assert(8n*(rx*ry*U*V)**2n>=27n*(rx*ry)**3n,"area threshold");areaChecks++;
    }
    assert(found,"five-point rank");
   }
   if(pinLarge)pinsWithLarge[side]++;
  }
  for(let i=0;i<n;i++){
   let a=A[i],af=new Map();
   for(let j=0;j<n;j++){
    let b=B[j],L=norm(sub(a.xy,b.xy)),[d,rx,ry]=support(a.t,b.t);assert(gcd(L,T)===d&&L%(d*d)===0n,"actual edge support");
    all.add(L);(a.t===b.t?same:cross).add(L);spectrumGcd=gcd(spectrumGcd,L);edges++;insert(af,L,b);insert(bf[j],L,a);
   }
   if(a.j===0){const F=B.filter(b=>b.t===a.t);if(new Set(F.map(b=>norm(sub(a.xy,b.xy)))).size===1)designated[0]++}
   inspect(a,af,0)
  }
  for(let j=0;j<n;j++){let b=B[j];if(b.j===0){const F=A.filter(a=>a.t===b.t);if(new Set(F.map(a=>norm(sub(a.xy,b.xy)))).size===1)designated[1]++}inspect(b,bf[j],1)}
  assert(designated[0]===H,"forward shells");if(mirror){assert(designated[1]===H,"reverse shells");assert(all.size<=n*n-H*(m*m+m-2)/2,"full palette upper bound")}
  const radius=max([...A,...B].flatMap(p=>p.xy.map(abs)));
  return {n,K:all.size,same:same.size,cross:cross.size,edges,gcd:spectrumGcd.toString(),maxFiber,largeBySide,pinsWithLarge,designated,collisionPairs,pairsChecked,detChecks,areaChecks,subperiod:radius<T,subperiodSquared:radius<T*T,radius:radius.toString(),T:T.toString()}
 }
 const specs=[
 {name:"compact-5",pairs:[[17,5,0],[29,13,1]],compact:[29,37,61,73,101],m:5},
 {name:"compact-9",pairs:[[17,5,0],[29,13,1]],compact:[17,29,37,41,53,61,73,89],m:9},
 {name:"compact-21",pairs:[[17,5,0],[29,13,1]],compact:[17,29,37,41,53,61,73,89],m:21},
 {name:"orbit-2-5",pairs:[[17,5,0],[29,13,1]],m:5},
 {name:"orbit-2-8",pairs:[[17,5,0],[29,13,1]],m:8},
 {name:"orbit-3-5",pairs:[[17,5,0],[37,13,0],[41,29,1]],m:5},
 {name:"orbit-3-8",pairs:[[17,5,0],[37,13,0],[41,29,1]],m:8},
 {name:"orbit-4-5",pairs:[[17,5,0],[37,13,0],[41,29,1],[61,53,1]],m:5},
 {name:"orbit-4-8",pairs:[[17,5,0],[37,13,0],[41,29,1],[61,53,1]],m:8},
 {name:"orbit-4-12",pairs:[[17,5,0],[37,13,0],[41,29,1],[61,53,1]],m:12},
 {name:"separated-2-6",pairs:[[1009,5,0],[1013,13,1]],m:6},
 {name:"separated-4-6",pairs:[[1009,5,0],[1013,13,0],[1021,29,1],[1033,53,1]],m:6},
 {name:"composite-2-6",pairs:[[17*37,5*41,0],[29*61,13*53,1]],m:6}
 ];
 return specs.map(spec=>{let S=setup(spec);return{spec,mirror:analyze(S.A,S.B,S,true),control:analyze(S.C,S.B,S,false)}})
}
console.log(JSON.stringify(experiment(),null,2));
