function wrapped(){
 const assert=(v,s)=>{if(!v)throw Error(s)},abs=x=>x<0n?-x:x;
 const N=([x,y])=>x*x-x*y+y*y, alt=([x,y])=>((2n*x-y)**2n+3n*y*y)/4n, mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u-y*v], cj=([x,y])=>[x-y,-y],add=([x,y],[u,v])=>[x+u,y+v],sub=([x,y],[u,v])=>[x-u,y-v],sc=([x,y],t)=>[t*x,t*y],dt=([x,y],[u,v])=>x*v-y*u, dot2=([x,y],[u,v])=>2n*x*u-x*v-y*u+2n*y*v;
 const gcd=(a,b)=>b?gcd(b,a%b):abs(a), mod=(a,m)=>(a%m+m)%m;
 const fac=n=>{let f=[];for(let i=2;i*i<=n;i++)while(n%i===0){f.push(i);n/=i}if(n>1)f.push(n);return f},good=f=>f.every(r=>r%3===1)&&new Set(f).size===f.length;
 const round=(a,b)=>{let r=mod(a,b);return (a-r)/b+(2n*r>=b?1n:0n)};
 let rows=[],edges=0;
 for(let x of [24,30,36,42]){
  let a=[BigInt(x),1n],p=N(a),ps=fac(Number(p));if(!good(ps))continue;
  let beta=null,q,qs,k0;
  for(let k=3;k<=100;k++){
   let z=add(sc(a,BigInt(k)),[1n,0n]),v=N(z),f=fac(Number(v));
   if(good(f)&&f.every(r=>r>Math.max(...ps))&&f.length>=2){beta=z;q=v;qs=f;k0=k;break}
  }
  if(!beta)continue;
  const P=p*q, R2=P*P-1n, tags=[[a,beta],[a,cj(beta)]];
  const selected=[...ps,...qs].map(BigInt), roots=selected.map(r=>{let rr=[];for(let u=0n;u<r;u++)if(mod(u*u+u+1n,r)===0n)rr.push(u);return rr});
  // The primes used are small enough for this exact residue-root enumeration.
  const eligible=z=>selected.every((r,j)=>roots[j].filter(s=>mod(z[0]+s*z[1],r)===0n).length===1);
  function point(h,i,j){let [u,v]=tags[h];return add(mul(u,v),add(sc(u,q*i),sc(v,p*j)))}
  function nearI(h,j){let [u,v]=tags[h];return round(-dot2(u,add(mul(u,v),sc(v,p*j))),2n*p*q)}
  for(const t of [3,5]){
   let near=[],far=[],used=new Set();
   // Select complete h=-t..t wrapped index bands at the same j residue.
   for(let r=0n;r<=BigInt(4*t)&&near.length<(2*t+1)*t;r++){
    let band=[];
    for(let h=-t;h<=t;h++){
     let j=r+q*BigInt(h), i0=nearI(0,j), entry=null;
     for(let d of [0n,1n,-1n,2n,-2n,3n,-3n,4n,-4n]){
      let i=i0+d,z=point(0,i,j);
      if(N(z)<=R2&&eligible(z)){entry={i,j,z};break}
     }
     if(entry)band.push(entry);
    }
    if(band.length===2*t+1)near.push(...band);
   }
   if(near.length!==(2*t+1)*t)continue;
   for(let j=-4*t;j<=4*t;j++)for(let d=-4*t;d<=4*t;d++){
    let J=BigInt(j),i=nearI(1,J)+BigInt(d),z=point(1,i,J);
    if(N(z)<=R2&&eligible(z))far.push({i,j:J,z});
   }
   far.sort((u,v)=>N(u.z)<N(v.z)?-1:N(u.z)>N(v.z)?1:0);
   far=far.slice(0,near.length);if(far.length!==near.length)continue;
   const A=[...near,...near.map(v=>({...v,z:cj(v.z)}))],B=[...far,...far.map(v=>({...v,z:cj(v.z)}))],all=[...A,...B];
   assert(new Set(all.map(v=>String(v.z))).size===all.length,"disjoint");
   let S=new Set(),mx=0,mxA=0,mxB=0;for(let [U,V] of [[A,B],[B,A]])for(let u of U){let F=new Map();for(let v of V){let z=sub(u.z,v.z),L=N(z);assert(L===alt(z),"independent norm");assert(gcd(L,P)===p||gcd(L,P)===q,"support");S.add(L);F.set(L,(F.get(L)||0)+1);edges++}let M=Math.max(...F.values());if(U===A)mxA=Math.max(mxA,M);else mxB=Math.max(mxB,M);mx=Math.max(mx,M)}
   const high=abs(dt(a,cj(beta))), low=abs(dt(a,beta));assert(low===1n&&3n*high*high>=q,"det");
   const actualR2=all.reduce((m,v)=>N(v.z)>m?N(v.z):m,0n);
   const nearResidues=new Map();for(const z of near){let r=mod(z.j,q);nearResidues.set(r,(nearResidues.get(r)||0)+1)}
   const primitive=[...S].reduce(gcd,0n)===1n;
   const cap=1+Number((()=>{let h=0n;while(3n*p*q*q*high*high*(h+1n)**2n<=16n*actualR2)h++;return h})());
   assert(S.size>=Math.ceil(near.length/(2*cap)),"palette cap");
   rows.push({x,k0,p:String(p),q:String(q),ps,qs,t,n:A.length,palette:S.size,radius2:String(actualR2),period2:String(P*P),nearDet:String(low),farDet:String(high),nearWrap:Math.max(...nearResidues.values()),farCap:cap,maxPinnedFromNear:mxA,maxPinnedFromFar:mxB,primitive,masks:[near,far].map(vs=>vs.map(v=>[String(v.i),String(v.j)]))});
  }
 }
 return {rows,edges_bidirectional:edges};
}
console.log(JSON.stringify(wrapped(),null,2));
