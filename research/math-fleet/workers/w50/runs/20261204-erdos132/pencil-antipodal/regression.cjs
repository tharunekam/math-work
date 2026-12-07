function checkSharp() {
  const gcd = (x, y) => { while (y !== 0n) [x, y] = [y, x % y]; return x < 0n ? -x : x; };
  function rat(n, d = 1n) {
    const c = gcd(n, d) * (d < 0n ? -1n : 1n);
    return [n / c, d / c];
  }
  const add = (a,b) => rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const sub = (a,b) => rat(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
  const sq = a => rat(a[0]*a[0],a[1]*a[1]);
  const str = a => a.join("/");
  const cmp = (a,b) => Number((a[0]*b[1] > b[0]*a[1]) - (a[0]*b[1] < b[0]*a[1]));
  const distSq=(a,b)=>add(sq(sub(a[0],b[0])),sq(sub(a[1],b[1])));
  const check=(x,m)=>{if(!x)throw Error(m);};
  let shellSites = 0, selectedCloser = 0, rowCount = 0;
  for (let m=1; m<=96; m++) {
    const n=BigInt(m), M=n+1n, C=[], O=[rat(0n),rat(0n)], V=[rat(1n,32n*n),rat(0n)];
    for(let j=1n;j<=n;j++){
      const den=M*M+j*j, a=M*M-j*j, b=2n*M*j;
      for(const i of [-1n,1n])for(const k of [-1n,1n])C.push([rat(i*a,den),rat(k*b,den)]);
    }
    const A=[...C,O,V];
    const distances=A.map(x=>distSq(x,V));
    const labels=[...new Map(distances.map(q=>[str(q),q])).values()].sort((a,b)=>cmp(b,a));
    const uniqueSite=new Set(C.map(x=>x.map(str).join(",")));
    const one=rat(1n);
    check(uniqueSite.size===4*m && C.every(x=>cmp(distSq(x,O),one)===0),"shell");
    check(new Set(labels.filter(z=>cmp(z,one)>0).map(str)).size===m,"sharp coefficient");
    const competing=labels[m];
    check(cmp(competing,one)<0 && cmp(competing,distSq(O,V))>0,"realized rank");
    const contested=C.filter(x=>cmp(distSq(x,V),competing)===0).length;
    check(contested===2,"two closer competing shell hits at equality");
    shellSites+=C.length;selectedCloser+=contested;rowCount++;
  }
  return {families:rowCount, largestShell:384, distinctShellSitesAcrossFamilies:shellSites,
          competingSelectedHits:selectedCloser, arithmetic:"reduced signed BigInt rational pairs"};
}

console.log(JSON.stringify(checkSharp(), null, 2));
