function experiment(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const abs=x=>x<0n?-x:x, mod=(x,m)=>((x%m)+m)%m;
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],neg=a=>[-a[0],-a[1]],conj=a=>[a[0],-a[1]],scale=(a,k)=>[a[0]*k,a[1]*k],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],norm=a=>a[0]*a[0]+a[1]*a[1],zero=a=>a[0]===0n&&a[1]===0n,eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
 const one=[1n,0n],ii=[0n,1n], product=a=>a.reduce((x,y)=>x*y,1n),gp=a=>a.reduce(mul,one);
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
 const inv=(a,m)=>{let t=0n,u=1n,r=m,s=mod(a,m);while(s){const q=r/s;[t,u]=[u,t-q*u];[r,s]=[s,r-q*s]}assert(r===1n,"nonunit");return mod(t,m)};
 const gmod=(a,m)=>[mod(a[0],m),mod(a[1],m)];
 const ginverse=(a,m)=>gmod(scale(conj(a),inv(norm(a),m)),m);
 const center=(x,m)=>{x=mod(x,m);return x*2n>m?x-m:x};
 const key=a=>a.join(",");
 const round=(a,b)=>a>=0n?(2n*a+b)/(2n*b):-((2n*(-a)+b)/(2n*b));
 const divexact=(a,b)=>{let c=mul(a,conj(b)),d=norm(b);assert(d>0n&&c[0]%d===0n&&c[1]%d===0n,"Gaussian division");return [c[0]/d,c[1]/d]};
 const ggcd=(a,b)=>{while(!zero(b)){let c=mul(a,conj(b)),d=norm(b),q=[round(c[0],d),round(c[1],d)];[a,b]=[b,sub(a,mul(q,b))]}return a};
 const max=a=>a.reduce((x,y)=>x>y?x:y,0n);
 function primePi(p){assert(p%4===1,"split");for(let d=2;d*d<=p;d++)assert(p%d!==0,"prime");for(let x=1;x*x<=p;x++){let y=Math.floor(Math.sqrt(p-x*x));if(y*y+x*x===p&&y>0)return [BigInt(x),BigInt(y)]}throw Error("no gaussian factor")}
 function choose2(m){return m*(m-1)/2}
 function f2(m){return choose2(Math.floor(m/2))+choose2(Math.ceil(m/2))}
 function f(m,r){let q=Math.floor(m/r),t=m%r;return (r-t)*choose2(q)+t*choose2(q+1)}
 function v_p(M,p){let v=0;assert(M>0n,"positive norm");while(M%p===0n){M/=p;v++}return v}
 function words(g,w){return Array.from({length:2**g},(_,i)=>i).filter(i=>i.toString(2).split("1").length-1<=w)}
 const bit=(w,i)=>(w>>i)&1;
 const configs=[
 {name:"full2",blocks:[[5],[13]],full:[0,1],w:2,L:1},
 {name:"full3",blocks:[[5],[13],[17]],full:[0,1,2],w:3,L:1},
 {name:"full4",blocks:[[5],[13],[17],[29]],full:[0,1,2,3],w:4,L:1},
 {name:"mixed4",blocks:[[5],[13],[17],[29]],full:[0,1],w:4,L:1},
 {name:"separated4",blocks:[[5,13],[29,37],[101,109],[1009,1013]],full:[0],w:4,L:1},
 {name:"optional4-ball",blocks:[[5],[13],[17],[29]],full:[],w:2,L:1},
 {name:"optional4-ball-shell3",blocks:[[5],[13],[17],[29]],full:[],w:2,L:3},
 {name:"optional6-ball",blocks:[[5],[13],[17],[29],[37],[41]],full:[],w:3,L:1},
 {name:"optional6-ball-shell3",blocks:[[5],[13],[17],[29],[37],[41]],full:[],w:3,L:3},
 {name:"mixed6-shell2",blocks:[[5],[13],[17],[29],[37],[41]],full:[0,2,4],w:6,L:2},
 {name:"separated5-ball-shell2",blocks:[[5,13],[17,29],[101,109],[1009,1013],[10009,10037]],full:[0],w:2,L:2},
 {name:"optional8-ball",blocks:[[5],[13],[17],[29],[37],[41],[53],[61]],full:[],w:4,L:1},
 {name:"optional8-ball-shell2",blocks:[[5],[13],[17],[29],[37],[41],[53],[61]],full:[],w:4,L:2}
 ];
 function construct(cfg){
  const P=cfg.blocks.map(b=>product(b.map(BigInt))),Q=product(P),pis=cfg.blocks.map(b=>gp(b.map(primePi))),g=P.length,ps=cfg.blocks.flat().map(BigInt);
  assert(new Set(ps.map(String)).size===ps.length,"distinct primes");
  const crt=rs=>{let z=[0n,0n];for(let i=0;i<g;i++){const h=Q/P[i];z=add(z,scale(rs[i],h*inv(h,P[i])))}return z.map(x=>center(x,Q))};
  const base=[],Bflip=[],Cflip=[],denoms=[];
  for(let i=0;i<g;i++){
   const t=crt(P.map((m,j)=>i===j?one:ginverse(pis[i],m)));
   const u=crt(P.map((m,j)=>i===j?(cfg.full.includes(i)?ii:one):ginverse(pis[i],m)));
   const z=gp([pis[i],t,u]),b=mul(conj(mul(pis[i],t)),u),c=mul(conj(mul(pis[i],u)),t);
   assert(norm(z)===norm(b)&&norm(z)===norm(c),"equal factor norms");
   for(let j=0;j<g;j++){
    if(j!==i)assert(eq(gmod(z,P[j]),gmod(b,P[j]))&&eq(gmod(z,P[j]),gmod(c,P[j])),"locked foreign residue");
    else assert(eq(gmod(c,P[j]),gmod(cfg.full.includes(i)?neg(b):b,P[j])),"local signed flip");
   }
   const d=ggcd(z,b),den=divexact(z,d),num=divexact(b,d);
   assert(norm(den)===norm(num)&&!eq(den,num)&&zero(gmod(sub(den,num),Q/P[i])),"reduced ratio lock");
   assert(4n*norm(den)>=(Q/P[i])**2n,"denominator bound");
   base.push(z);Bflip.push(b);Cflip.push(c);denoms.push(norm(den));
  }
  const b0=gp(base),W=words(g,cfg.w),A=[],B=[],tags=[];
  for(let l=0;l<cfg.L;l++){
   const s=1n+BigInt(l)*Q;
   for(const w of W){A.push(sub(b0,scale(gp(base.map((z,i)=>bit(w,i)?Cflip[i]:z)),s)));B.push(scale(gp(base.map((z,i)=>bit(w,i)?Bflip[i]:z)),s));tags.push(w)}
  }
  const all=A.concat(B),G=all.reduce(ggcd,[0n,0n]);assert(gcd(norm(G),Q)===1n,"common divisor uses active prime");
  const m0=norm(divexact(b0,G));
  if(cfg.w===g){assert(m0%product(denoms)===0n,"full denominator product");assert(4n**BigInt(g)*m0>=Q**BigInt(2*g-2),"normalized radius bound")}
  return {P,Q,ps,g,A,B,tags,b0,W,G,m0,denoms};
 }
 function measure(cfg,C,control){
  const A=control?C.A.map(a=>add(a,[C.Q,C.Q])):C.A,B=C.B,n=A.length,ps=C.ps;
  assert(n===B.length&&new Set(A.concat(B).map(key)).size===2*n,"disjoint");
  const palette=new Set(),As=Array.from({length:n},()=>new Map()),Bs=Array.from({length:n},()=>new Map());
  let gcdNorm=0n,maxCross=0n,minD=null,supportChecks=0,edgeCount=0;const supports=new Set();
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   const M=norm(sub(A[i],B[j]));assert(M>0n,"positive cross norm");palette.add(M);gcdNorm=gcd(gcdNorm,M);if(M>maxCross)maxCross=M;
   let d=1n;
   for(let k=0;k<C.g;k++){const hit=cfg.full.includes(k)||!(bit(C.tags[i],k)&&bit(C.tags[j],k));for(const p0 of cfg.blocks[k]){let p=BigInt(p0);assert((M%p===0n)===hit,"prime support");if(hit)d*=p;supportChecks++}}
   supports.add(d);if(minD===null||d<minD)minD=d;edgeCount++;
   if(!As[i].has(M))As[i].set(M,[]);As[i].get(M).push(j);
   if(!Bs[j].has(M))Bs[j].set(M,[]);Bs[j].get(M).push(i);
  }
  let fiberChecks=0,localChecks=0,chordPairs=0,primeChordChecks=0,largestFiber=0,zeroResiduePairs=0;
  for(const [pins,targets,maps] of [[A,B,As],[B,A,Bs]])for(let i=0;i<n;i++)for(const [M,ids] of maps[i]){
   const m=ids.length;if(m>largestFiber)largestFiber=m;if(m<2)continue;fiberChecks++;
   const ds=ids.map(j=>sub(targets[j],pins[i]));
   for(const p of ps){if(M%p!==0n)continue;const r=ds.map(z=>gmod(z,p));assert(new Set(r.map(key)).size<=2,"two residue vectors");
    let sum=0,e=v_p(M,p);
    for(let j=0;j<m;j++)for(let k=0;k<j;k++){
     const v=v_p(norm(sub(ds[j],ds[k])),p);sum+=v;primeChordChecks++;
     if(eq(r[j],r[k])){if(zero(r[j])){assert(v>=2,"zero-zero cost");zeroResiduePairs++}else assert(v>=e+2,"nonzero same residue cost")}
     else if(zero(r[j])||zero(r[k])){assert(v>=1,"zero-mixed cost");zeroResiduePairs++}
    }
    assert(sum>=3*f2(m),"weighted fiber cost");localChecks++;
   }
   chordPairs+=choose2(m);
  }
  const G=A.concat(B).reduce(ggcd,[0n,0n]),gn=norm(G),radius=max(A.concat(B).map(norm)),normRadius=radius/gn;
  assert(radius%gn===0n&&maxCross%gn===0n,"Gaussian-normalized radius");
  const firstMax=maps=>max(maps[0].values?Array.from(maps[0].values(),x=>BigInt(x.length)):[]);
  const minPin=Math.min(...As.map(m=>m.size),...Bs.map(m=>m.size));
  const maxPin=Math.max(...As.map(m=>m.size),...Bs.map(m=>m.size));
  if(!control){assert(eq(A[0],[0n,0n])&&eq(B[0],C.b0),"distinguished pins");assert(As[0].size===cfg.L&&Bs[0].size===cfg.L,"actual shell labels");assert(firstMax(As)===BigInt(C.W.length)&&firstMax(Bs)===BigInt(C.W.length),"actual shell cardinalities");if(cfg.full.length===0){assert(A.every((a,i)=>eq(a,sub(C.b0,B[i]))),"global exchange reflection");assert(palette.size<=n*(n+1)/2,"global symmetric bound")}}
  return {control,n,tag_count:C.W.length,shells:cfg.L,K:palette.size,edgeCount,supportChecks,supports:supports.size,minD:String(minD),gcdNorm:String(gcdNorm),Gnorm:String(gn),radiusSquared:String(radius),normalizedRadiusSquared:String(normRadius),maxCrossSquared:String(maxCross),normalizedMaxCrossSquared:String(maxCross/gn),Q:String(C.Q),subperiod:normRadius<C.Q*C.Q,minPin,maxPin,largestFiber,firstA_labels:As[0].size,firstB_labels:Bs[0].size,firstA_max:Number(firstMax(As)),firstB_max:Number(firstMax(Bs)),fiberChecks,localChecks,chordPairs,primeChordChecks,zeroResiduePairs,denominatorProductChecked:!control&&cfg.w===C.g};
 }
 const results=[];
 for(const cfg of configs){const C=construct(cfg);for(const control of [false,true])results.push({name:cfg.name,...measure(cfg,C,control)})}
 // Exhaustive small actual-circle masks exercise zero residues and r>2.
 let circleMasks=0,circlePrimeChecks=0,circlePairChecks=0,zeroGroupChecks=0;
 for(const M0 of [25,65,125,169]){const M=BigInt(M0),S=[];for(let x=-Math.floor(Math.sqrt(M0));x<=Math.floor(Math.sqrt(M0));x++)for(let y=-Math.floor(Math.sqrt(M0));y<=Math.floor(Math.sqrt(M0));y++)if(x*x+y*y===M0)S.push([BigInt(x),BigInt(y)]);
  const pp=[5n,13n].filter(p=>M%p===0n);for(const p of pp){const residues=S.map(z=>gmod(z,p)),vs=S.map((z,j)=>S.map((w,k)=>j===k?0:v_p(norm(sub(z,w)),p)));
   for(let mask=1;mask<2**S.length;mask++){const ids=[];for(let j=0;j<S.length;j++)if(bit(mask,j))ids.push(j);const m=ids.length;if(m<2)continue;circleMasks++;
    let r=Math.max(2,new Set(ids.map(j=>key(residues[j]))).size),sum=0,e=v_p(M,p);if(ids.some(j=>zero(residues[j])))zeroGroupChecks++;
    for(let j=0;j<m;j++)for(let k=0;k<j;k++){const a=ids[j],b=ids[k],v=vs[a][b];sum+=v;circlePairChecks++;if(eq(residues[a],residues[b])&&!zero(residues[a]))assert(v>=e+2,"small mask higher valuation");}
    assert(sum>=3*f(m,r),"general residue count");circlePrimeChecks++;
   }
  }
 }
 return {configs,results,small_circle_masks:{circleMasks,circlePrimeChecks,circlePairChecks,zeroGroupChecks}};
}
console.log(JSON.stringify(experiment(),null,2));
