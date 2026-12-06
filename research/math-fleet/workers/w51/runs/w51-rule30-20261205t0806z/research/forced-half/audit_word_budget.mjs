function allPeriodAudit() {
  let scalarOrders=0,scalarWindows=0,driverChecks=0,physicalUpdates=0;
  const examples=[];
  for(let L=1;L<=85;L++)for(let k=0;k<=17;k++) {
    const x=2n**BigInt(k),v=BigInt(L),N=2n**BigInt(k*L);
    if(v>x)continue;
    let mass=0n;
    for(let p=1;p<=L;p++) {
      // At phase zero, if h is not a multiple of p, each of the first
      // h mod p positions occurs one extra time. The binomial product
      // counts all word/seed pairs at this independent physical horizon.
      const h=k*L,q=Math.floor(h/p),r=h%p;
      const incidence=(1n+2n**BigInt(q+1))**BigInt(r)*(1n+2n**BigInt(q))**BigInt(p-r)-N;
      if((x-v)*incidence>BigInt(p)*N)throw Error("order certificate");
      mass+=incidence;scalarOrders++;
    }
    if((x-v)*mass>(v*(v+1n)/2n)*N)throw Error("all-order budget");
    if(x>v+v*(v+1n)/2n && mass>=N)throw Error("finite existence threshold");
    scalarWindows++;
  }
  for(let L=1;L<=12;L++)for(const [a,e,m] of [[0,0,1],[13,2,3]]) {
    const tri=L*(L+1)/2;
    let k=0;while(2**k<=L+tri)k++;
    const h=k*L;let result;
    for(let i=0;i<Math.min(65536,2**h);i++) {
      let latest=-1,works=true;
      for(let p=1;p<=L&&works;p++)for(let z=1;z<2**p;z++) {
        let x=BigInt(a+2**e*m*i),hit=-1;
        for(let t=0;t<e+h;t++) {
          const w=(z>>>(t%p))&1;
          if(t>=e&&w===1&&Number(x&1n)===((z>>>((t+1)%p))&1)){hit=t;break;}
          x=(x>>1n)^(x|((x<<1n)+BigInt(w)));physicalUpdates++;
        }
        driverChecks++;
        if(hit<0){works=false;break;}
        latest=Math.max(latest,hit);
      }
      if(works){result={L,k,a,e,m,index:i,seed:a+2**e*m*i,latest_hit:latest,horizon:e+h};break;}
    }
    if(!result)throw Error("missing physical example");
    examples.push(result);
  }
  return {scalar_orders:scalarOrders,scalar_windows:scalarWindows,direct_driver_checks:driverChecks,physical_updates:physicalUpdates,examples};
}

console.log(JSON.stringify(allPeriodAudit(),null,2));
