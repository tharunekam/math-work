"use strict";
const complexExperiment = function complexExperiment(){
 const ck=(b,s)=>{if(!b)throw Error(s)};
 const zero=[0n,0n],add=(x,y)=>[x[0]+y[0],x[1]+y[1]],sub=(x,y)=>[x[0]-y[0],x[1]-y[1]],mul=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]],star=x=>[x[0],-x[1]],N=x=>x[0]*x[0]+x[1]*x[1],eq=(x,y)=>x[0]===y[0]&&x[1]===y[1],sc=(x,k)=>[x[0]*k,x[1]*k];
 const d=2,M=5,D=7;
 const g=[[2n,1n],[3n,2n],[10n,1n],[10n,3n],[28n,15n],[22n,23n]].reduce(mul,[1n,0n]);
 const pow=(x,j)=>{let p=[1n,0n];for(let k=0;k<j;k++)p=mul(p,x);return p};
 const basis=Array.from({length:D+1},(_,j)=>mul(pow(g,j),pow(star(g),D-j)));
 const key=x=>x.map(String).join(":");
 const autocorr=c=>Array.from({length:c.length},(_,k)=>key(c.slice(k).reduce((s,x,j)=>add(s,mul(x,star(c[j]))),zero))).join(",");
 const pad=p=>Array.from({length:d+1},(_,i)=>p[i]||zero);
 const point=(p,v)=>{p=pad(p);v=pad(v);const c=Array.from({length:D+1},(_,i)=>i<=d?p[i]:i>=M?v[i-M]:zero);const i=p.findIndex(x=>N(x)!==0n);ck(i>=0,"zero first polynomial");
 for(let j=0;j<=d;j++)ck(eq(mul(v[j],p[i]),mul(p[j],v[i])),"not scalar slope");
 return {p,v,i,c,coord:c.reduce((s,x,j)=>add(s,mul(x,basis[j])),zero)};};
 const sameSlope=(a,b)=>eq(mul(a.v[a.i],b.p[b.i]),mul(b.v[b.i],a.p[a.i]));
 const sameProjective=(a,b)=>{if(a.i!==b.i)return false;return a.p.every((x,j)=>eq(mul(x,b.p[b.i]),mul(b.p[j],a.p[a.i])))};
 const circleRow=a=>{const h=mul(a.v[a.i],star(a.p[a.i]));return [N(a.v[a.i]),h[0],h[1],N(a.p[a.i])]};
 const det=m=>{if(m.length===1)return m[0][0];let s=0n;for(let j=0;j<m.length;j++)s+=BigInt(j%2?-1:1)*m[0][j]*det(m.slice(1).map(row=>row.filter((_,k)=>k!==j)));return s};
 function run(h,t,control,extra){
  const L=Array.from({length:h},(_,i)=>BigInt(i+2)**2n+1n).reduce((a,b)=>a*b,1n);
  const w=Array.from({length:h},(_,i)=>{const j=BigInt(i+2),k=L/(j*j+1n);return [k*(j*j-1n),2n*k*j]});
  const A=[],B=[];
  for(let k=1;k<=t;k++){
   let a=BigInt(100*k),b=a+40n;
   let ap=[a*L,0n],av=[2n*a*L,0n],bp=[b*L,0n],bv=[-b*L,0n];
   A.push(point([ap],[av]));B.push(point([bp],[bv]));
   for(let j=0;j<h;j++){
    const wv=w[control?(j+1)%h:j];
    B.push(point([sub(ap,w[j])],[sub(av,sc(wv,3n))]));
    A.push(point([sub(bp,sc(w[j],2n))],[sub(bv,wv)]));
   }
  }
  if(extra)for(let j=1;j<=Math.floor(h/2);j++){
   let x=[[(BigInt(j)+300n)*L,L],[L,BigInt(j)*L],[L,0n]],y=[[(BigInt(j)+500n)*L,-L],[L,-BigInt(j)*L],[0n,L]];
   let s=[BigInt(j%5)-2n,BigInt(j%3)+1n],r=[BigInt(j%7)+1n,-BigInt(j%4)-1n];
   A.push(point(x,x.map(v=>mul(v,s))));B.push(point(y,y.map(v=>mul(v,r))));
  }
  const n=A.length;ck(n===B.length,"balance");
  ck(new Set([...A,...B].map(x=>key(x.coord))).size===2*n,"disjoint");
  const seen=new Map(),inverse=new Map(),fibers=[A.map(()=>new Map()),B.map(()=>new Map())];
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   let a=A[i],b=B[j],L=N(sub(a.coord,b.coord)).toString();
   let ac=autocorr(a.c.map((x,k)=>sub(x,b.c[k])));
   ck(!seen.has(ac)||seen.get(ac)===L,"ac to distance");ck(!inverse.has(L)||inverse.get(L)===ac,"distance to ac");
   seen.set(ac,L);inverse.set(L,ac);
   for(const [side,k,p,q] of [[0,i,a,b],[1,j,b,a]]){let f=fibers[side][k];if(!f.has(L))f.set(L,[]);f.get(L).push(q);}
  }
  let unequalMax=0,nonprojectiveMax=0,pinnedMax=0,branches3=0,circleChecks=0,excludePinChecks=0,nonprojEdges=0,large=[0,0];
  for(let side=0;side<2;side++)for(let i=0;i<n;i++){
   const pin=(side===0?A:B)[i];let pinpeak=0;
   for(let targets of fibers[side][i].values()){
    pinnedMax=Math.max(pinnedMax,targets.length);
    const unequal=targets.filter(q=>!sameSlope(pin,q)),nonproj=unequal.filter(q=>!sameProjective(pin,q));
    unequalMax=Math.max(unequalMax,unequal.length);nonprojectiveMax=Math.max(nonprojectiveMax,nonproj.length);pinpeak=Math.max(pinpeak,unequal.length);nonprojEdges+=nonproj.length;
    ck(nonproj.length<=4,"nonprojective bound");
    const ordered=new Map();for(let q of unequal){let x=autocorr(pin.p.map((v,k)=>sub(v,q.p[k])));if(!ordered.has(x))ordered.set(x,[]);ordered.get(x).push(q)}
    ck(ordered.size<=2,"ordered split");
    for(let group of ordered.values()){
     for(let j=0;j<group.length;j++)for(let k=0;k<j;k++)ck(!sameSlope(group[j],group[k]),"duplicate slope in branch");
     if(group.length>=3){
      branches3++;ck(group.every(q=>sameProjective(pin,q)),"large branch not projective");
      const triple=group.slice(0,3).map(circleRow);ck(det([...triple,circleRow(pin)])!==0n,"circle passes through pin or rank deficient");excludePinChecks++;
      for(let q of group.slice(3)){ck(det([...triple,circleRow(q)])===0n,"circle determinant");circleChecks++;}
     }
    }
   }
   if(pinpeak>=h)large[side]++;
  }
  if(!control)ck(large[0]>=t&&large[1]>=t,"missing actual large unequal-slope fiber");
  return {h,t,control,extra,n,edges:n*n,palette:seen.size,max_pinned:pinnedMax,max_unequal_slope:unequalMax,max_unequal_and_nonprojective:nonprojectiveMax,large_unequal_pins_A:large[0],large_unequal_pins_B:large[1],large_ordered_branches:branches3,circle_checks:circleChecks,pin_exclusion_checks:excludePinChecks,directed_nonprojective_edges:nonprojEdges};
 }
 const rows=[];for(let h of [4,8,16,32,64])for(let t of [1,2])for(let control of [false,true])for(let extra of [false,true])rows.push(run(h,t,control,extra));
 return {classification:"RESEARCH_ONLY",rows,total_edges:rows.reduce((s,r)=>s+r.edges,0),total_large_ordered_branches:rows.reduce((s,r)=>s+r.large_ordered_branches,0),total_circle_checks:rows.reduce((s,r)=>s+r.circle_checks,0),total_pin_exclusion_checks:rows.reduce((s,r)=>s+r.pin_exclusion_checks,0),total_directed_nonprojective_edges:rows.reduce((s,r)=>s+r.directed_nonprojective_edges,0)};
};
console.log(JSON.stringify(complexExperiment(),null,2));
