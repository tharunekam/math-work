// Exact conjugate-axis transport using the earlier bundled parameters.
function experiment(){
 const assert=(v,m)=>{if(!v)throw Error(m)},abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},lcm=(a,b)=>abs(a*b)/gcd(a,b),mod=(a,m)=>(a%m+m)%m;
 const inv=(a,m)=>{let x=0n,y=1n,b=m;a=mod(a,m);while(a){let q=b/a;[b,a]=[a,b-q*a];[x,y]=[y,x-q*y]}assert(b===1n,"inverse");return mod(x,m)};
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],sc=(v,k)=>v.map(x=>x*k),sub=(a,b)=>a.map((x,i)=>x-b[i]),norm=([a,b])=>a*a+b*b,dot=([a,b],[c,d])=>a*c+b*d,det=([a,b],[c,d])=>a*d-b*c,eq=(a,b)=>a.every((x,i)=>x===b[i]),gp=a=>a.reduce(mul,[1n,0n]),max=(a,b)=>a>b?a:b,key=a=>a.join(",");
 const seedFactors=[[1,2],[3,2],[1,10],[3,10]];
 function run(factors,s,seedT=null){
  const F=factors.map(a=>a.map(BigInt)),ps=F.map(norm),Q=ps.reduce((a,b)=>a*b,1n),S=Q*Q,m=2**F.length,U=Array.from({length:m},(_,h)=>gp(F.map((f,i)=>h&(1<<(F.length-1-i))?conj(f):f)));
  let D=U.reduce((d,[a])=>lcm(d,a),1n);assert(gcd(D,2n*S)===1n,"D coprime");
  const T=seedT===null?2n*S*(inv(2n*S,D)+D):BigInt(seedT),q=1n+T*T,W=Q*q;
  assert(T%(2n*S)===0n,"T residue");
  const A=(h,x)=>sc(mul(U[h],[x,q]),q),B=(h,y,sg)=>mul(U[h],[(q-2n)*y,q*q+BigInt(sg)*2n*T*y]);
  const ok=(h,y)=>mul([y,1n],conj(U[h])).every(x=>x%Q===0n)&&ps.every(p=>(y*y+1n)%(p*p)!==0n)&&gcd(y,q)===1n;
  const membership=p=>{let a=[];for(let h=0;h<m;h++)for(const sg of [-1,1])if(det(sub(p,mul(U[h],[0n,q*q])),mul(U[h],[q-2n,BigInt(sg)*2n*T]))===0n)a.push(h+":"+sg);return a.join(",")};
  const X=[],Y=Array.from({length:m},()=>[]),Y0=[],witness=[],opts=[];
  if(seedT===null){
   assert((T*T-1n)%D===0n,"integral complementary intersections");
   for(let h=0;h<m/2;h++){
    let k=m-1-h,[a,b]=U[h],v=b*(q-2n)/a;assert(a*v===b*(q-2n)&&eq(U[k],conj(U[h])),"complement");
    let y=2n*T+v,z=2n*T-v,yp=-2n*T+v,zp=-2n*T-v;
    assert(eq(B(h,y,-1),B(k,z,-1))&&eq(B(h,yp,1),B(k,zp,1)),"intersection");
    Y[h].push([y,1],[yp,1],[yp,-1]);Y[k].push([z,-1],[z,1],[zp,-1]);
    witness.push([h,[h,y,1],[k,z,-1]],[k,[k,zp,-1],[h,yp,1]]);
   }
  }else{
   for(let h=0;h<m;h++)for(let g=0;g<m;g++)for(let k=0;k<m;k++){
    if(h===g||h===k||dot(U[h],U[g])===dot(U[h],U[k]))continue;
    const a=sc(U[k],Q),b=mul(mul(U[h],U[h]),conj(U[g])),c=sub(sub(sc(U[h],2n*Q),a),b),d=det(a,b);if(d===0n)continue;
    const rhs=mul([-2n*T,T*T-1n],c),ny=-det(a,rhs),nz=det(rhs,b);if(ny%d||nz%d)continue;
    const y=ny/d,z=nz/d;if(!ok(g,y)||!ok(k,z))continue;
    if(eq(B(g,y,1),B(k,z,-1))||membership(B(g,y,1))!==g+":1"||membership(B(k,z,-1))!==k+":-1")continue;
    opts.push([h,g,k,y,z]);
   }
   const wmap=new Map();
   for(const [h,g,k,y,z] of opts){
    let req=[[g,y,1],[k,z,-1],[m-1-g,-y,-1],[m-1-k,-z,1]],N=Y.map(a=>new Map(a.map(v=>[key(v),v])));
    for(const [j,v,sg] of req)N[j].set(key([v,sg]),[v,sg]);
    if(Math.max(...N.map(a=>a.size))>s)continue;
    for(let j=0;j<m;j++)Y[j]=[...N[j].values()];
    for(const w of [[h,[g,y,1],[k,z,-1]],[m-1-h,[m-1-g,-y,-1],[m-1-k,-z,1]]])wmap.set(w.flat().join(","),w);
   }witness.push(...wmap.values());assert(witness.length>0,"nonlocal witness");
  }
  for(let h=0;h<m;h++){
   let [a,b]=U[h],root=mod(-b*inv(a,Q),Q),xs=[];
   for(let j=0;xs.length<s&&j<10000;j++){let x=root+Q*BigInt(j);if(ok(h,x))xs.push(x)}
   assert(xs.length===s,"pin quota");X.push(xs);Y0.push(xs.map(x=>[x,1]));
   for(const x of xs){if(Y[h].length>=s)break;if(!Y[h].some(v=>eq(v,[x,1])))Y[h].push([x,1])}
   assert(Y[h].length===s&&Y[h].every(([y])=>ok(h,y)),"target quota");
  }
  // Mirror the actual pin and target masks, not merely the profile residues.
  for(let h=0;h<m/2;h++){let k=m-1-h;
   X[k]=X[h].map(x=>-x);Y[k]=Y[h].map(([y,sg])=>[-y,-sg]);Y0[k]=Y0[h].map(([y,sg])=>[-y,-sg]);
   assert(X[k].every(x=>ok(k,x))&&Y[k].every(([y])=>ok(k,y)),"mirrored orientation");
  }
  let AA=X.flatMap((xs,h)=>xs.map(x=>A(h,x))),n0=AA.length,corner=gp([conj(U[0]),conj(U[0]),[1n,-T],[1n,-T]]);AA.push(corner);
  function count(Y){
   let BB=Y.flatMap((ys,h)=>ys.map(([y,sg])=>B(h,y,sg)));BB.push([-corner[0],corner[1]]);
   assert(new Set([...AA,...BB].map(key)).size===2*AA.length,"disjoint");
   let pal=new Set(),bins=new Map(),G=0n,fiber=0,R=[...AA,...BB].map(norm).reduce(max,0n);
   assert(R<W**4n,"subperiod");
   for(let i=0;i<AA.length;i++){let row=new Map();for(let j=0;j<BB.length;j++){
    let L=norm(sub(AA[i],BB[j]));assert(L>0n,"positive");G=gcd(G,L);pal.add(L);row.set(L,(row.get(L)||0)+1);
    if(i<n0&&j<n0){assert(L%W===0n&&gcd(L/W,W)===1n,"exact core valuation");let v=bins.get(L)||new Set();v.add(dot(U[Math.floor(i/s)],U[Math.floor(j/s)]));bins.set(L,v)}
   }fiber=Math.max(fiber,...row.values())}
   assert(G===1n,"primitive");
   const replay=new Set();for(const a of AA)for(const b of BB)replay.add(norm(a)+norm(b)-2n*dot(a,b));
   assert(replay.size===pal.size&&[...replay].every(x=>pal.has(x)),"dot replay");
   return {BB,pal,bins,G,R,fiber,cross:[...bins.values()].filter(v=>v.size>1).length};
  }
  const P=count(Y),C=count(Y0),pins=new Set(),wlabels=new Set(),wpairs=new Set();
  for(const [h,a,b] of witness){
   const u=B(...a),v=B(...b);assert(!eq(u,v)&&P.BB.some(z=>eq(z,u))&&P.BB.some(z=>eq(z,v)),"two attained endpoints");
   assert(dot(U[h],U[a[0]])!==dot(U[h],U[b[0]]),"different angle");
   if(seedT!==null)assert(h!==a[0]&&h!==b[0]&&membership(u)===a[0]+":"+a[2]&&membership(v)===b[0]+":"+b[2],"unique nonlocal memberships");
   for(const x of X[h]){let p=A(h,x),L=norm(sub(p,u));assert(L===norm(sub(p,v))&&P.bins.get(L).size>1,"actual cross-angle");pins.add(key(p));wlabels.add(L);wpairs.add(key(p)+"/"+[key(u),key(v)].sort().join("/"))}
  }
  return {mode:seedT===null?"complement-intersection":"unique-nonlocal",factors,T,Q,s,n:n0+1,K:P.pal.size,controlK:C.pal.size,options:opts.length,witness,pins:pins.size,witnessPairs:wpairs.size,witnessLabels:wlabels.size,crossAngleLabels:P.cross,controlCrossAngleLabels:C.cross,maxFiber:P.fiber,controlMaxFiber:C.fiber,radiusSquared:P.R,controlRadiusSquared:C.R,periodSquared:W**4n,completePairsBoth:2*(n0+1)**2,exactCoreChecksBoth:2*n0*n0,scalarsA:X,scalarsB:Y,controlScalarsB:Y0};
 }
 const out=[];
 const seed=[[[...seedFactors,[7,2]],"2060486015421084839631583696913210693686639766839766586165151644646787874048269154005315890300"],[[...seedFactors,[5,2],[7,2]],"171619347260524807698179904038805029433946029563044812680622824778178790726523766235798170840930780967320193651375799641983528439057130521197190556250"]];
 for(let i=0;i<seed.length;i++)for(const s of (i===0?[3,5,9]:[3,5]))out.push(run(seed[i][0],s,seed[i][1]));
 return out;
}
console.log(JSON.stringify(experiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
