"use strict";
// Exact BigInt regression for unshifted hereditary five-trade theorem.
function verify() {
  const A=(ok,msg)=>{if(!ok)throw Error(msg)};
  let c={donors:0,triples:0,rawProper:0,roleChecks:0,nativeExclusions:0,matchings:0,weightedCases:0,weightedPairs:0,positiveResiduals:0,intervalCases:0,plantedTrades:0,assignedRecords:0,positiveReuseRejections:0,sameOffsetAssignments:0,oldSharingChecks:0};
  const key=x=>x.toString();
  const inc=(m,k,x)=>m.set(k,(m.get(k)||0n)+x);
  function b3(row){let s=new Set; A(new Set(row.map(key)).size===row.length,"duplicate sites");for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){let z=key(row[i]+row[j]+row[k]);A(!s.has(z),"not B3");s.add(z);c.triples++}return row}
  function native(row){let s=new Set;for(let i=0;i<row.length;i++)for(let j=i+1;j<row.length;j++){let d=row[i]-row[j];if(d<0n)d=-d;A(!s.has(key(d)),"not Sidon");s.add(key(d))}return s}
  function records(X,Y,D){
    let P=[];for(let x of X)for(let y of Y)P.push({v:x+y,x,y});
    P.sort((a,b)=>a.v<b.v?-1:a.v>b.v?1:0);A(new Set(P.map(p=>key(p.v))).size===P.length,"pair injection");
    let raw=new Map,shared=new Map,all=new Map,matching=new Map;
    for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
      let p=P[j],q=P[i],u=key(p.v-q.v);inc(all,u,1n);
      if(p.x===q.x||p.y===q.y)inc(shared,u,1n);else{
        A(!D.has(u),"native proper offset");c.nativeExclusions++;let a=raw.get(u)||[];a.push([p.x,p.y,q.x,q.y]);raw.set(u,a);c.rawProper++;
      }
    }
    for(let [u,R] of raw){for(let k=0;k<4;k++){A(new Set(R.map(r=>key(r[k]))).size===R.length,"role injectivity");c.roleChecks+=R.length}
      A(R.length<=Math.min(X.length,Y.length),"raw capacity");
      let used=new Set,S=[];for(let r of R)if(r.every(x=>!used.has(key(x)))){S.push(r);for(let x of r)used.add(key(x))}
      A(5*S.length>=R.length,"matching fraction");matching.set(u,S);c.matchings++;
    }
    for(let [u,n] of shared){A(D.has(u)&&n<=BigInt(X.length+Y.length),"shared native cap")}
    return {P,raw,shared,all,matching,X,Y};
  }
  function weighted(R,D,T,weights){
    let t=T.length;A(t>0,"empty weighted case");let W=weights.map(BigInt),s=W.reduce((a,b)=>a+b,0n),s2=W.reduce((a,b)=>a+b*b,0n),conv=new Map;
    for(let p of R.P)for(let i=0;i<t;i++)inc(conv,key(p.v+T[i]),W[i]);
    let E=0n;for(let v of conv.values())E+=v*v;
    let H=T[t-1]-T[0],L=R.P[R.P.length-1].v-R.P[0].v+H+1n,K=BigInt(R.P.length),f=0n,g=0n,dc=0n;
    for(let u of D)if(BigInt(u)<=H)dc++;
    let pairs=0n,good=0n;let th=BigInt(Math.max(1,Math.floor(Math.min(R.X.length,R.Y.length)/3))),M=BigInt(Math.min(R.X.length,R.Y.length));
    for(let i=0;i<t;i++)for(let j=i+1;j<t;j++){
      let u=key(T[j]-T[i]),w=W[i]*W[j],v=BigInt((R.raw.get(u)||[]).length);
      f+=w*v;g+=w*(R.shared.get(u)||0n);pairs+=w;if(v>=th)good+=w;c.weightedPairs++;
    }
    A(E===K*s2+2n*(f+g),"exact weighted identity");A(E*L>=K*K*s*s,"CS");
    A(g<=BigInt(R.X.length+R.Y.length)*dc*s2,"shared weighted cap");
    let residual=K*K*s*s-L*(K+2n*BigInt(R.X.length+R.Y.length)*dc)*s2;
    A(2n*f*L>=residual,"hereditary lower bound");if(residual>0n)c.positiveResiduals++;
    A(f<=(th-1n)*(pairs-good)+M*good,"threshold upper");
    c.weightedCases++;
  }
  function interval(R,D,n){
    let H=n-1n,K=BigInt(R.P.length),L=R.P[R.P.length-1].v-R.P[0].v+H+1n,dc=0n,f=0n,g=0n;
    for(let u of D)if(BigInt(u)<=H)dc++;
    for(let [u,v] of R.raw){let d=BigInt(u);if(d<n)f+=(n-d)*BigInt(v.length)}
    for(let [u,v] of R.shared){let d=BigInt(u);if(d<n)g+=(n-d)*v}
    let E=K*n+2n*(f+g);
    A(E*L>=K*K*n*n,"interval CS");A(g<=BigInt(R.X.length+R.Y.length)*dc*n,"interval shared");
    let residual=K*K*n*n-L*(K+2n*BigInt(R.X.length+R.Y.length)*dc)*n;
    A(2n*f*L>=residual,"interval bound");if(residual>0n)c.positiveResiduals++;
    c.intervalCases++;
  }
  function field(p){let B=3*p;return Array.from({length:p},(_,t)=>BigInt(1+t+B*((t*t)%p)+B*B*((t*t*t)%p)))}
  let rng=1729;const rand=n=>{rng=(1664525*rng+1013904223)>>>0;return rng%n};
  for(let p of [11,17,23,31,43,61]){
    let row=b3(field(p)),D=native(row);c.donors++;
    let X=row.filter((_,i)=>i%2===0),Y=row.filter((_,i)=>i%2===1),R=records(X,Y,D);
    let span=R.P[R.P.length-1].v-R.P[0].v;
    interval(R,D,4n*(span+1n));interval(R,D,16n*(span+1n));
    let oldCount=Math.max(3,Math.floor(p/3)),old=row.slice(0,oldCount),late=row.slice(oldCount),X2=late.filter((_,i)=>i%2===0),Y2=late.filter((_,i)=>i%2===1),R2=records(X2,Y2,D),P=[old.filter((_,i)=>i%3===0),old.filter((_,i)=>i%3===1),old.filter((_,i)=>i%3===2)];
    let T=[];for(let a of P[0])for(let b of P[1])for(let d of P[2])T.push(a+b+d);
    T.sort((a,b)=>a<b?-1:a>b?1:0);A(new Set(T.map(key)).size===T.length,"rainbow old injection");
    for(let trial=0;trial<8;trial++){let U=T.filter(()=>rand(4)!==0);if(!U.length)U=[T[0]];weighted(R2,D,U,U.map(()=>1+rand(7)))}
    for(let trial=0;trial<8;trial++){let U=new Set;while(U.size<18)U.add(BigInt(rand(2000)));let V=[...U].sort((a,b)=>a<b?-1:1);weighted(R,D,V,V.map(()=>1+rand(5)))}
  }
  // Planted exact unshifted five-versus-five trades, equal offsets, and
  // cross-offset shared-driver conflicts in actual integer B3 rows.
  let pow=1n,base=17n;const basis=()=>{let v=pow;pow*=base;return v};
  let U=basis(),old=[],pools=[[],[],[]],pairs=[];
  for(let k=0;k<4;k++){
    let b1=basis(),b2=basis(),a1=basis(),a2=basis(),a3=basis(),b3v=a1+a2+a3+U-b1-b2;
    let lo=[a1,a2,a3],hi=[b1,b2,b3v];
    old.push(...lo,...hi);for(let i=0;i<3;i++)pools[i].push(lo[i],hi[i]);pairs.push([lo,hi]);
  }
  // A second offset shares an old site with a first pair but no sites
  // within its own pair. Both offsets are actual triple-label differences.
  let v0=[pairs[0][0][0],pairs[1][0][1],pairs[2][0][2]],v1=[pairs[1][1][0],pairs[2][1][1],pairs[3][1][2]];
  const sum=r=>r.reduce((a,b)=>a+b,0n);
  let off=sum(v1)-sum(v0);if(off<0n){[v0,v1]=[v1,v0];off=-off}
  A(off>0n&&off!==U,"second offset");
  let blocks=[],row=[...old];
  for(let j=0;j<3;j++){
    let X=[],Y=[],R0=[],R1=[];
    for(let i=0;i<6;i++){let x0=basis(),y=basis(),x=basis(),y0=x+y-x0-U;X.push(x0,x);Y.push(y,y0);R0.push([x,y,x0,y0])}
    // one shared positive driver across offsets, all other late sites private
    for(let i=0;i<3;i++){let x0=basis(),y=basis(),x=i===0?R0[0][0]:basis();
      // if shared driver is too small, y is higher and ensures positivity
      let y0=x+y-x0-off;A(y0>0n,"positive plant");
      X.push(x0);if(i!==0)X.push(x);Y.push(y,y0);R1.push([x,y,x0,y0]);
    }
    row.push(...X,...Y);blocks.push({X,Y,R0,R1});
  }
  b3(row);c.donors++;let D=native(row),allT=[];for(let a of pools[0])for(let b of pools[1])for(let d of pools[2])allT.push(a+b+d);
  A(new Set(allT.map(key)).size===allT.length,"plant old labels");
  for(let block of blocks){
    let R=records(block.X,block.Y,D);
    let T=[...new Set([...pairs.flat().map(sum),sum(v0),sum(v1)])].sort((a,b)=>a<b?-1:1);weighted(R,D,T,T.map((_,i)=>i+1));
    let selected=[],siteLoad=new Map;
    for(let i=0;i<5;i++){
      let [lo,hi]=i<4?pairs[i]:[v0,v1],u=sum(hi)-sum(lo),oldset=new Set([...lo,...hi].map(key));
      A(oldset.size===6,"old-disjoint trade");
      let candidates=(i<4?block.R0:block.R1),chosen=null;
      for(let r of candidates){
        let blocked=false;
        for(let s of selected){
          let same=s.u===u,share=[...oldset].some(x=>s.oldset.has(x));
          if(share)c.oldSharingChecks++;
          if((same||share)&&r.some(x=>s.r.includes(x))){blocked=true;c.positiveReuseRejections++;break}
        }
        if(!blocked){chosen=r;break}
      }
      A(chosen!==null,"assignment failed");A(chosen[0]+chosen[1]-chosen[2]-chosen[3]===u,"actual offset");
      A(sum(lo)+chosen[0]+chosen[1]===sum(hi)+chosen[2]+chosen[3],"actual trade");
      A(new Set([...lo,...hi,...chosen].map(key)).size===10,"ten distinct sites");
      if(i<4)c.sameOffsetAssignments++;for(let x of chosen)inc(siteLoad,key(x),1n);
      selected.push({r:chosen,u,oldset});c.assignedRecords++;c.plantedTrades++;
    }
  }
  A(c.positiveResiduals>0&&c.positiveReuseRejections>0&&c.oldSharingChecks>0&&c.plantedTrades===15,"nonvacuous coverage");
  return c;
}
console.log(JSON.stringify(verify()));
