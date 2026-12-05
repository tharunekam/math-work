'use strict';
// Independent finite examples for cubic-modulus witness matching.
function makeField(q) {
  let coef;
  outer: for(let c=0;c<q;c++) for(let b=0;b<q;b++) for(let a=1;a<q;a++) {
    let root=false;
    for(let x=0;x<q;x++) if((x*x*x-c*x*x-b*x-a)%q===0) {root=true;break;}
    if(!root) {coef=[a,b,c];break outer;}
  }
  function mul(x,y) {
    const x0=x%q,x1=Math.floor(x/q)%q,x2=Math.floor(x/q/q);
    const y0=y%q,y1=Math.floor(y/q)%q,y2=Math.floor(y/q/q);
    const v=[x0*y0,x0*y1+x1*y0,x0*y2+x1*y1+x2*y0,x1*y2+x2*y1,x2*y2];
    for(let k=4;k>=3;k--) for(let j=0;j<3;j++) v[k-3+j]+=v[k]*coef[j];
    return v[0]%q+q*(v[1]%q)+q*q*(v[2]%q);
  }
  function pow(x,n) {
    let z=1;
    while(n>0) {if(n%2===1) z=mul(z,x);x=mul(x,x);n=Math.floor(n/2);}
    return z;
  }
  const N=q**3-1, factors=[];
  let rest=N;
  for(let p=2;p*p<=rest;p++) if(rest%p===0) {
    factors.push(p); while(rest%p===0) rest/=p;
  }
  if(rest>1) factors.push(rest);
  let g=2;
  while(factors.some(p=>pow(g,N/p)===1)) g++;
  const log=new Int32Array(N+1), exp=new Int32Array(N);
  let h=1;
  for(let j=0;j<N;j++) {log[h]=j;exp[j]=h;h=mul(h,g);}
  if(h!==1) throw Error('incomplete generator cycle');
  return {N,log,exp};
}

function testModuli(q) {
  const {N, log}=makeField(q);
  const a=Array.from({length:q},(_,i)=>log[q+i]).sort((x,y)=>x-y);
  const L=a[q-1]-a[0], width=Math.floor(L/2), sep=Math.max(1,Math.floor(L/1000));
  const triples=new Map(), pairs=[];
  for(let i=0;i<q;i++) for(let j=i;j<q;j++) {
    if(i<j) pairs.push([i,j,a[i]+a[j]]);
    for(let k=j;k<q;k++) {
      const value=a[i]+a[j]+a[k]; if(triples.has(value)) throw Error("ordinary triple collision");
      triples.set(value,i===j||j===k?null:[i,j,k]);
    }
  }
  const original=new Set(a), rows=[];
  for(const M of [N,Math.floor(N/4),Math.floor(N/9),Math.floor(N/16),Math.floor(N/31)]) {
    let allSites=0, sitesWithTwo=0, sitesWithThree=0, minGoodTwo=Infinity, minMax=Infinity, maxMatching=0;
    let supports=0, minPerSite=Infinity;
    const reach=M===N?2*N:width;
    for(const anchor of a) {
      let goodTwo=0, best=0;
      for(let k=-Math.floor(reach/M);k<=Math.floor(reach/M);k++) {
        const y=anchor+k*M;
        if(Math.abs(y-anchor)<=sep) continue;
        allSites++;
        const used=new Set();let count=0;
        for(const [u,v,ps] of pairs) {
          const t=triples.get(y+ps);
          if(!t) continue;
          const ids=[u,v,...t];
          const vals=[anchor,y,...ids.map(i=>a[i])].sort((x,y)=>x-y);
          if(vals.some((v,i)=>i>0&&v-vals[i-1]<=sep)) continue;
          if(ids.some(i=>used.has(i))) continue;
          if(original.has(y)) throw Error("separated witness at an old vertex");
          if(y+a[u]+a[v]!==t.reduce((sm,i)=>sm+a[i],0)) throw Error("incorrect signed witness");
          ids.forEach(i=>used.add(i)); count++;
        }
        if(count>=2){goodTwo++;sitesWithTwo++;}
        if(count>=3)sitesWithThree++;
        minPerSite=Math.min(minPerSite,count);supports+=count;best=Math.max(best,count);maxMatching=Math.max(maxMatching,count);
      }
      minGoodTwo=Math.min(minGoodTwo,goodTwo);minMax=Math.min(minMax,best);
    }
    if(M===N && (supports!==0 || allSites!==4*q)) throw Error("Bose cubic-modulus endpoint");
    if(q===73 && M===Math.floor(N/9) && (allSites!==584 || minPerSite<7 || supports!==5334)) throw Error("explicit separated certificate");
    rows.push({q,N,M,r:sep,allSites,sitesWithTwo,sitesWithThree,minGoodTwo,minMax,minPerSite,maxMatching,supports});
  }
  return rows;
}
for(const q of [23,31,41,47,59,73]) for(const row of testModuli(q)) console.log(JSON.stringify(row));
