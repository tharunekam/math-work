function run() {
  const check=(x,msg)=>{if(!x)throw new Error(msg)};
  const out={profiles:0,unsafePairsOfRows:0,unsafeTriangleLosses:0,heavyCases:0,
    maxOrder:0,maxRows:0,populationsWithHoles:0,equalityInLayerBound:0};
  let leastSurplus=null;
  for(let k=2;k<=7;k++){
    const rad=k<6?4:3;
    for(let state=0;state<rad**k;state++) {
      const w=Array.from({length:k},(_,i)=>1+Math.floor(state/rad**i)%rad);
      const n=w.reduce((a,b)=>a+b,0), q=w.reduce((a,b)=>a+b*b,0);
      const l=[],r=[];let t=0;for(const a of w){l.push(t);r.push(t+=a)}
      for(let mask=0;mask<(k<=5?2**(k-1):4);mask++){
        const y=[0];for(let i=1;i<k;i++)y.push(y[i-1]+1+((mask>>(i-1))&1));
        const sums=new Map(),caps=new Map([[0,Math.max(...w)]]);
        for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){
          const v=y[j]-y[i];sums.set(v,(sums.get(v)||0)+Math.min(w[i],w[j]));
          caps.set(v,Math.max(caps.get(v)||0,Math.floor((w[i]+w[j])/2)));
        }
        const layer=[...caps.values()].reduce((a,b)=>a+b);
        check(layer>=n,"vertical layer count");if(layer===n)out.equalityInLayerBound++;
        const heavy=2*Math.max(...w)>=n;let good=(q-n)/2,loss=0;
        for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){
          const cert=2*sums.get(y[j]-y[i])<=n;
          if(cert){good+=w[i]*w[j];continue}
          check(!heavy,"all gaps should be safe from a heavy row");
          out.unsafePairsOfRows++;
          check(2*(l[j]-l[i])<n && 2*(r[j]-r[i])<n,"CDF half-open interval");
          const d=Math.max(0,2*r[j]-n-2*l[i]);
          if(d)out.unsafeTriangleLosses++;
          const overlap=Math.max(0,Math.min(2*r[i],2*r[j]-n)-Math.max(2*l[i],2*l[j]-n));
          check(d===overlap,"half-offset rank overlap");loss+=d*d;
        }
        if(heavy) {check(2*good===n*(n-1),"heavy consumes every pair");out.heavyCases++;}
        else {
          check(loss<=2*q,"squared rank overlaps");
          check(8*good+4*n>=n*n+2*q,"good edge mass");
          const surplus=8*good+4*n-n*n-2*q;
          if(leastSurplus===null||surplus<leastSurplus.surplus)leastSurplus={w,y,surplus};
        }
        out.profiles++;if(mask)out.populationsWithHoles++;
        out.maxRows=Math.max(out.maxRows,k);out.maxOrder=Math.max(out.maxOrder,n);
      }
    }
  }
  const grids=[];
  for(const k of [2,3,4,5,8,16,32,64,128]) {
    const m=4096,n=k*m;let rare=0,edges=0,labels=0;
    for(let i=0;i<m;i++)for(let j=0;j<k;j++) {
      if(i===0&&j===0)continue;
      const mult=(m-i)*(k-j)*(i*j===0?1:2);
      edges+=mult;labels++;if(mult<=n)rare++;
    }
    check(2*edges===n*(n-1)&&labels===n-1,"irrational grid multiplicities");
    grids.push({rows:k,columns:m,n,rare,labels});
  }
  return {...out,leastSurplus,grids};
}

console.log(JSON.stringify(run(), null, 2));
