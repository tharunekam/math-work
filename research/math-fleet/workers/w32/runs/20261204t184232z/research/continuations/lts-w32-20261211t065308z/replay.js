function independentReplay(ladders,constant){
 const assert=(x,m)=>{if(!x)throw Error(m)}, abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let z=a%b;a=b;b=z}return a}, mod=(x,p)=>(x%p+p)%p;
 const dot=(x,y)=>x[0]*y[0]+x[1]*y[1], norm=x=>dot(x,x), cprod=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[1]*y[0]+x[0]*y[1]], conj=x=>[x[0],-x[1]], mul=(x,c)=>[x[0]*c,x[1]*c], prod=a=>a.reduce(cprod,[1n,0n]), key=x=>x.join(":");
 const powers=(f,k)=>{let a=[[1n,0n]];for(let j=1;j<=k;j++)a.push(cprod(a[j-1],f));return a};
 const split=p=>{if(p===100000880001937n)return [10000044n,1n];for(let a=1n;a*a<p;a++)for(let b=1n;a*a+b*b<=p;b++)if(a*a+b*b===p)return[a,b];throw Error("split")};
 const val=(x,p)=>{let j=0;assert(x>0n,"zero label");while(x%p===0n){x/=p;j++}return j};
 const parse=C=>C.map(a=>({v:a.xy.map(BigInt),s:BigInt(a.support),h:a.h}));
 let out=[],total=0,projectionChecks=0,angleChecks=0,primeChecks=0;
 function checkCase(A,B,Q,ps,Fa,Fb,ctrlFa,ctrlFb,expected,mode){
  const scale=mode==="constant"?Q*ps.reduce((x,y)=>x*y,1n):Q,N=A.length,n=N*Fa.length;
  function extend(C,F){let out=[];for(let j=0;j<F.length;j++)for(let a of C)out.push({...a,j,v:cprod(F[j],a.v),r:norm(F[j])*norm(a.v)});return out}
  const X=extend(A,Fa),Y=extend(B,Fb),XX=extend(A,ctrlFa),YY=extend(B,ctrlFb);
  assert(new Set([...X,...Y].map(a=>key(a.v))).size===2*n,"color cardinality");
  assert(new Set([...XX,...YY].map(a=>key(a.v))).size===2*n,"control cardinality");
  let K=new Set(),CK=new Set(),gd=0n,cgd=0n,min=n,max=0,off=new Map(),layers=Array.from({length:Fa.length},()=>new Set()),fixed=new Set(),maxRadius=0n;
  for(let p of [...X,...Y]){assert(p.r===norm(p.v),"norm multiplication");if(p.r>maxRadius)maxRadius=p.r}
  for(let a of X){let row=new Map();for(let b of Y){let z=a.r+b.r-2n*dot(a.v,b.v);assert(z>0n&&z%scale===0n,"distance");z/=scale;K.add(z);gd=gcd(gd,z);row.set(z,(row.get(z)||0)+1);
    assert(gcd(z,Q)===b.s,"target support");primeChecks++;
    if(mode==="ladder"){let d=Math.abs(a.j-b.j),k=Fa.length-1,v=val(z,5n);assert(d===0?v>=k:v===k-d,"layer valuation");layers[d].add(z);
      if(a.s!==b.s){let pairs=off.get(z);if(!pairs){pairs=new Set();off.set(z,pairs)}pairs.add(a.j*Fa.length+b.j)}}
    else for(let p of ps){assert(z%p!==0n,"constant residual unit");primeChecks++}
   }min=Math.min(min,row.size);for(let f of row.values())max=Math.max(max,f)}
  for(let a of XX)for(let b of YY){let z=a.r+b.r-2n*dot(a.v,b.v);assert(z%Q===0n,"control label");z/=Q;CK.add(z);cgd=gcd(cgd,z)}
  total+=2*n*n;
  assert(K.size===expected.palette&&CK.size===expected.control&&min===expected.minPin&&String(gd)===expected.normalizedGcd&&String(maxRadius)===expected.maxRadiusSquared,"published complete counts");
  if(mode==="ladder"){assert(layers.every((l,i)=>l.size===expected.profileCounts[i]),"profile size");assert([...off.values()].filter(x=>x.size>=2).length===expected.offSupportTransportLabels,"off-support transport")}
  else assert(String(cgd)===expected.controlRawGcdOverQ,"control gcd");
  let targets=expected.seed.flat().map(BigInt).concat([100000880001937n]), factors=targets.map(split), maxC=0,minC=n;
  for(let h=0;h<2**targets.length;h++){
    let f=factors.map((z,i)=>h&(1<<i)?conj(z):z),U=prod(f),sum=0;
    for(let R of [...new Set(B.map(b=>b.s))]){
      let C=prod(f.filter((_,i)=>R%targets[i]===0n)),L=mul(cprod(U,C),R),Lnorm=norm(L),Lbar=conj(L);
      assert(Lnorm===Q*R**3n,"lattice norm");
      const zclass=z=>key(cprod(z,Lbar).map(x=>mod(x,Lnorm)));
      let base=B.filter(b=>b.s===R).map(b=>b.v.map(x=>x/Q)),baseC=new Set(base.map(zclass)).size;sum+=baseC;
      for(let f0 of Fb){let actual=new Set(base.map(z=>zclass(cprod(z,f0)))).size;projectionChecks+=base.length;assert(actual===baseC,"projection automorphism");}
    }maxC=Math.max(maxC,sum);minC=Math.min(minC,sum)
  }
  assert(maxC===N&&minC===N,"fully injective base projections");
  let radialBound=null;
  if(mode==="constant"){
    let groups=(C)=>{let m=new Map();for(let a of C){let k=String(norm(a.v));if(!m.has(k))m.set(k,[]);m.get(k).push(a)}return [...m.values()]};
    let ga=groups(A),gb=groups(B);let best=0;
    for(let a of ga)for(let b of gb){let prodSet=new Set();for(let x of a)for(let y of b)prodSet.add(key(cprod(x.v,conj(y.v))));best=Math.max(best,prodSet.size)}
    const profiles=new Set();for(let a of Fa)for(let b of Fb)profiles.add(key(cprod(a,conj(b))));
    assert(profiles.size===Fa.length*Fb.length,"unique signed profiles");
    const a0=A[0].v,b0=B[0].v,cp=cprod(a0,conj(b0));assert(cp[1]!==0n,"nonreal base cross product");
    for(let a of Fa)for(let b of Fb){let v=cprod(cprod(a,conj(b)),cp),z=norm(a)*norm(a0)+norm(b)*norm(b0)-2n*v[0];assert(z%scale===0n,"fixed edge");fixed.add(z/scale);angleChecks++}
    assert(fixed.size===profiles.size&&fixed.size===expected.fixedEdgeLabels,"fixed edge exact");
    radialBound=Math.ceil(profiles.size*best/2);assert(K.size>=radialBound,"radial bound");
  }
  out.push({mode,n,completePalette:K.size,controlPalette:CK.size,normalizedGcd:String(gd),minPin:min,maxPinMultiplicity:max,projectionMin:minC,projectionMax:maxC,fixedEdgeLabels:mode==="constant"?fixed.size:null,radialProductBound:radialBound,exactRawRadiusSquared:String(maxRadius)})
 }
 for(let c of ladders){let A=parse(c.coordinateDigestInput.A),B=parse(c.coordinateDigestInput.B),k=c.k,Q=BigInt(c.Q),pi=powers([2n,1n],k),ba=powers([2n,-1n],k),F=pi.map((x,j)=>cprod(x,ba[k-j])),unit=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]],CF=F.map((x,j)=>cprod(x,unit[Math.floor(j/2)%4]));checkCase(A,B,Q,[5n],F,F,CF,CF,c,"ladder")}
 for(let c of constant){let base=ladders.find(x=>x.baseN===c.baseN&&x.k===2),A=parse(base.coordinateDigestInput.A),B=parse(base.coordinateDigestInput.B),ps=c.auxiliaryPrimes.map(BigInt),fs=c.factors.map(x=>x.map(BigInt)),M=2**c.b;
   function F(second){let arr=[];for(let h=0;h<M;h++){let f=[1n,0n];for(let j=0;j<ps.length;j++){let i=second?j-c.b:j;let p=fs[j];let a=i<0||i>=c.b?[ps[j],0n]:(h&(1<<i))?cprod(p,p):cprod(conj(p),conj(p));f=cprod(f,a)}arr.push(f)}return arr}
   let Fa=F(false),Fb=F(true);checkCase(A,B,BigInt(c.Q),ps,Fa,Fb,Fa,Fa,c,"constant")
 }
 return {configurations:out.length*2,completeMixedEdges:total,projectionChecks,angleChecks,primeChecks,results:out};
}
const fs=require('fs'); console.log(JSON.stringify(independentReplay(JSON.parse(fs.readFileSync(process.argv[2]||'rotation-ladder.json','utf8')),JSON.parse(fs.readFileSync(process.argv[3]||'constant-profile.json','utf8'))),null,2));
