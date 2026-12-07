function physicalRegression() {
  let state=0x72af0f31;
  const next=(n)=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;};
  const key=(p)=>p[0]+","+p[1];
  const sq=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
  const origin=[0,0], tally={configurations:0,unequalRadiusObserverPairs:0,prefixBonferroniTests:0,withCentre:0,maxSites:0,maxSharedSpokes:0,maxRadii:0,maxCore:0,representative:null,smallCountBranch:0,physicalPowerBranch:0};
  for(const radius of [5,13,25,65,85,325,1105,1885,5525,32045]) {
    const full=[];
    for(let x=-radius;x<=radius;x++){
      const y=Math.floor(Math.sqrt(radius**2-x**2));
      if(x*x+y*y!==radius**2) continue;
      full.push([x,y]);if(y!==0)full.push([x,-y]);
    }
    const poolMap=new Map(); const put=(p)=>{if(sq(p,origin)!==radius**2)poolMap.set(key(p),p);};
    put(origin);
    for(const p of full){
      for(const shift of [-radius,1,2,radius]) {put([p[0]+shift,p[1]]);put([p[0],p[1]+shift]);}
      for(const factor of [2,3,4])put([factor*p[0],factor*p[1]]);
    }
    for(let j=1;j<=25;j++) {put([j,0]);put([j,j]);put([j-radius,radius+1]);}
    const pool=[...poolMap.values()];
    for(let trial=0;trial<220;trial++) {
      const B=full.filter((p,i)=>trial%9===0 || (trial%9===1?i%4!==3:next(10)>trial%7));
      if(B.length<3)continue;
      const X=new Map(), k=1+next(Math.min(50,3*B.length));
      if(trial%4===0) X.set(key(origin),origin);
      if(trial%5===0)for(let j=1;j<=Math.min(k,10);j++)if(j!==radius)X.set(key([j,0]),[j,0]);
      while(X.size<k){const p=pool[next(pool.length)];X.set(key(p),p);}
      const A=[...B,...X.values()], n=A.length, m=B.length, old=new Set(), spectrum=new Map();
      for(let i=0;i<n;i++)for(let j=0;j<i;j++){
        const d=sq(A[i],A[j]);
        if(!Number.isSafeInteger(d)||d===0)throw Error("invalid squared distance");
        spectrum.set(d,(spectrum.get(d)||0)+1);if(i<m)old.add(d);
      }
      const D=spectrum.size,db=old.size,rare=[...spectrum.values()].filter(a=>a<=n).length;
      if(!([D,db,m].every(Number.isInteger))||m>3*db||D>=rare+Math.floor(n/2))throw Error("core/global bound");
      const observers=[...X.values()].filter(x=>sq(x,origin)>0);
      const values=observers.map(p=>new Set(B.map(x=>sq(x,p)))),radii=observers.map(p=>sq(p,origin));
      const overlap=(a,b)=>[...a].reduce((sum,d)=>sum+Number(b.has(d)),0);
      const cubicBound=220n**3n*BigInt(db)**4n;
      for(let i=0;i<observers.length;i++)for(let j=0;j<i;j++)if(radii[i]!==radii[j]) {
        const I=overlap(values[i],values[j]);tally.unequalRadiusObserverPairs++;
        if(BigInt(I)**3n*BigInt(m)**2n>cubicBound)throw Error("physical signed overlap");
        if(I>tally.maxSharedSpokes) {
          tally.maxSharedSpokes=I;tally.representative={radius,m,n,coreDistances:db,totalDistances:D,observerA:observers[i],observerB:observers[j],commonSquaredValues:I};
        }
      }
      const tried=new Set(), chosen=[];let maxI=0;
      for(let i=0;i<observers.length;i++){
        if(tried.has(radii[i]))continue;tried.add(radii[i]);
        if(2*values[i].size<m)throw Error("spoke cardinality");
        for(const j of chosen)maxI=Math.max(maxI,overlap(values[i],values[j]));
        chosen.push(i);const t=chosen.length;
        if(t*m>2*D+t*(t-1)*maxI)throw Error("physical Bonferroni");
        tally.prefixBonferroniTests++;
      }
      const s=chosen.length; const cap=rare+Math.floor(n/2);
      if(s*m<=4*D)tally.smallCountBranch++;
      else{
        tally.physicalPowerBranch++;
        if(BigInt(m)**8n>5390n**3n*BigInt(D)**3n*BigInt(db)**4n)throw Error("mixed power");
      }
      if(s*m>4*cap&&BigInt(m)**8n>(40n*BigInt(cap))**7n)throw Error("canonical rarity");
      tally.configurations++;tally.withCentre+=Number(X.has(key(origin)));
      tally.maxSites=Math.max(n,tally.maxSites);tally.maxCore=Math.max(m,tally.maxCore);tally.maxRadii=Math.max(s,tally.maxRadii);
    }
  }
  return tally;
}

console.log(JSON.stringify(physicalRegression(),null,2));
