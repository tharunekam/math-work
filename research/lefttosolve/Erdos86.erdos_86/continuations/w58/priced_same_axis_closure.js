"use strict";
function replay(){
 const ck=(x,s)=>{if(!x)throw Error(s)},pc=x=>{let z=0;while(x){x&=x-1;z++}return z};let seed=581226;const rand=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
 let o={schema:1,graphs:{},fixed_networks:0,fixed_first_repairs:0,fixed_second_cuts:0,fixed_compressions:0,positive_first_gains:0,positive_second_deletions:0,literal_candidates:0,row_optimal_networks:0,fair_first_repairs:0,fair_second_cuts:0,fair_compressions:0,nonempty_initial_support:0,strict_capacity_increases:0,retained_capacity_equalities:0};
 for(let n=2;n<=4;n++){
  let N=1<<n,m=n-1,K=N/2,E=[],ix=new Map(),F=[];for(let x=0;x<N;x++)for(let j=0;j<n;j++)if(!(x>>j&1)){ix.set(x*n+j,E.length);E.push([x,j])}
  const eid=(x,j)=>ix.get((x&~(1<<j))*n+j),bit=e=>1n<<BigInt(e),has=(g,e)=>!!(g&bit(e));
  for(let x=0;x<N;x++)for(let j=0;j<n;j++)for(let k=j+1;k<n;k++)if(!(x&(1<<j|1<<k)))F.push({j,k,e:[eid(x,j),eid(x^(1<<k),j),eid(x,k),eid(x^(1<<j),k)]});
  const fm=F.map(f=>f.e.reduce((s,e)=>s|bit(e),0n)),valid=g=>fm.every(f=>(f&g)!==f),gs=[];
  if(n<=3){for(let g=0n;g<1n<<BigInt(E.length);g++)if(valid(g))gs.push(g)}else for(let t=0;t<20;t++){let g=0n,a=E.map((_,e)=>e);for(let j=a.length-1;j>0;j--){let k=rand()%(j+1);[a[j],a[k]]=[a[k],a[j]]}for(const e of a)if(valid(g|bit(e))&&(t%2===0||rand()%5!==0))g|=bit(e);gs.push(g)}
  o.graphs[n]=gs.length;
  const score=(g,q)=>4*m*E.reduce((z,_,e)=>z+Number(has(g,e)),0)-2*q*fm.reduce((z,f)=>z+Number((f&g)===0n),0);
  for(let i=0;i<n;i++){
   let sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1)),si=new Map(sites.map((x,k)=>[x,k])),L=[],cross=sites.map(x=>eid(x,i)),edgeToCopy=new Map();
   for(const x of sites)for(let j=0;j<n;j++)if(j!==i&&!(x>>j&1)){let l=L.length,a=eid(x,j),b=eid(x^(1<<i),j);L.push({u:si.get(x),v:si.get(x^(1<<j)),a,b,j,par:pc(x)%2});edgeToCopy.set(a,[l,0]);edgeToCopy.set(b,[l,1])}
   const isOn=(T,u)=>!!(T>>u&1),both=(T,l)=>isOn(T,L[l].u)&&isOn(T,L[l].v),none=(T,l)=>!isOn(T,L[l].u)&&!isOn(T,L[l].v);
   function net(g,q,phase){
    let T0=0;cross.forEach((e,u)=>{if(has(g,e))T0|=1<<u});
    let dbl=L.map(({a,b})=>has(g,a)&&has(g,b)),z=L.map(({a,b})=>!has(g,a)&&!has(g,b)),sc=L.map(()=>[0,0]);
    for(const f of F)if(f.j!==i&&f.k!==i){let a=f.e.filter(e=>has(g,e));if(a.length===1){let [l,c]=edgeToCopy.get(a[0]);sc[l][c]++}}
    let c=L.map((l,k)=>dbl[k]?4*m+(phase===-1?q*(sc[k][0]+sc[k][1]):2*q*sc[k][l.par^(phase>>l.j&1)]):0);
    const conf=T=>L.map((_,l)=>dbl[l]&&both(T,l)?l:-1).filter(l=>l>=0);
    const cost=T=>4*m*(K-pc(T))+L.reduce((s,_,l)=>s+(dbl[l]&&both(T,l)?c[l]:z[l]&&none(T,l)?2*q:0),0);
    let best=Infinity,mins=[];for(let T=0;T<1<<K;T++){let a=cost(T);if(a<best){best=a;mins=[T]}else if(a===best)mins.push(T)}
    const P=new Set(mins.flatMap(conf));ck(conf(T0).length===0,"initial independence");return {g,T0,dbl,z,sc,c,conf,cost,best,mins,P}
   }
   function matching(D){let used=new Set();for(let l of D){let {u,v}=L[l];if(used.has(u)||used.has(v))return false;used.add(u);used.add(v)}return true}
   function physical(g,T,D,labels){let out=g;cross.forEach((e,u)=>{out=isOn(T,u)?out|bit(e):out&~bit(e)});D.forEach((l,k)=>{let a=labels[k]?L[l].b:L[l].a;ck(has(out,a),"deleted edge present");out&=~bit(a)});ck(valid(out),"literal square-free");return out}
   const labels=(D,phase)=>D.map(l=>L[l].par^(phase>>L[l].j&1));
   const subset=(a,b)=>a.every(l=>b.has(l));
   const equal=(a,b)=>a.length===b.length&&subset(a,new Set(b));
   function monotone(A,B,D){let DD=new Set(D);for(let l=0;l<L.length;l++){ck(B.z[l]===A.z[l],"Z unchanged");ck(B.dbl[l]===(A.dbl[l]&&!DD.has(l)),"L shrinks exactly");if(B.dbl[l]){ck(B.c[l]>=A.c[l],"capacity nondecreasing");if(B.c[l]>A.c[l])o.strict_capacity_increases++}}}
   for(const g of gs)for(const q of [0,1,2]){
    let phase=0,A=net(g,q,phase),base=score(g,q),g0=A.cost(A.T0)-A.best;o.fixed_networks++;if(g0>0)o.positive_first_gains++;
    ck(matching([...A.P]),"fixed union matching");
    for(const T1 of (n===4?A.mins.slice(0,4):A.mins)){
     let D1=A.conf(T1),g1=physical(g,T1,D1,labels(D1,phase)),B=net(g1,q,phase);o.fixed_first_repairs++;
     ck(matching(D1)&&score(g1,q)-base===g0,"exact first priced gain");
     monotone(A,B,D1);ck(B.cost(B.T0)===B.best,"fixed phase idempotence");
     ck(subset([...B.P],new Set([...A.P].filter(l=>!D1.includes(l)))),"nested fixed support");
     for(const T2 of (n===4?B.mins.slice(0,4):B.mins)){
      let D2=B.conf(T2),D=[...D1,...D2],g2=physical(g1,T2,D2,labels(D2,phase));o.fixed_second_cuts++;if(D2.length)o.positive_second_deletions++;
      ck(equal(D,A.conf(T2))&&A.cost(T2)===A.best,"fixed compressed minimum");
      ck(D2.every(l=>B.c[l]===A.c[l]),"fixed no later charge increment");o.retained_capacity_equalities+=D2.length;
      ck(g2===physical(g,T2,D,labels(D,phase))&&score(g2,q)===score(g1,q),"fixed literal compression");o.fixed_compressions++;
     }
    }
    if(n===4)continue;
    let H=net(g,q,-1),rowopt=true;
    // Independent literal enumeration, including nonmatching conflict masks.
    outer: for(let T=0;T<1<<K;T++){let D=H.conf(T);for(let a=0;a<1<<D.length;a++){let h=physical(g,T,D,D.map((_,k)=>a>>k&1));o.literal_candidates++;if(score(h,q)>base){rowopt=false;break outer}}}
    if(!rowopt)continue;
    o.row_optimal_networks++;ck(H.cost(H.T0)===H.best&&matching([...H.P]),"fair initial optimal");if(H.P.size)o.nonempty_initial_support++;
    let phases=Array.from({length:1<<n},(_,x)=>x).filter(x=>!(x>>i&1));
    for(const T1 of H.mins){
     let D1=H.conf(T1);
     for(const p of phases){let g1=physical(g,T1,D1,labels(D1,p)),J=net(g1,q,-1);o.fair_first_repairs++;
      ck(score(g1,q)===base&&J.cost(J.T0)===J.best,"fair phase neutrality");
      monotone(H,J,D1);
      ck(subset([...J.P],new Set([...H.P].filter(l=>!D1.includes(l)))),"nested fair support");
      for(const T2 of J.mins){let D2=J.conf(T2),D=[...D1,...D2];o.fair_second_cuts++;
       ck(equal(D,H.conf(T2))&&H.cost(T2)===H.best,"fair compressed cut");
       ck(D2.every(l=>J.c[l]===H.c[l]),"fair no charge increment");
       // A different phase is deliberately used for the second stage.
       let p2=p^((1<<n)-1)^(1<<i),g2=physical(g1,T2,D2,labels(D2,p2));
       ck(score(g2,q)===base&&g2===physical(g,T2,D,[...labels(D1,p),...labels(D2,p2)]),"fair mixed-phase literal compression");o.fair_compressions++;
      }
     }
    }
   }
  }
 }
 return o
}
console.log(JSON.stringify(replay(),null,2));
