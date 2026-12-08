"use strict";
function audit(){
  let seed=0x56e1b309;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
  const check=(b,s)=>{if(!b)throw Error(s)};
  function rank(xs){let p=new Map();for(let a of xs){while(a){let j=31-Math.clz32(a);if(p.has(j))a^=p.get(j);else{p.set(j,a);break}}}return p.size}
  function span(xs){let a=[0];for(let x of xs)if(!a.includes(x))a=a.concat(a.map(y=>y^x));return a.sort((x,y)=>x-y)}
  function subspaces(n,d){let prev=[[0]],all=prev.slice();for(let j=1;j<=d;j++){let mp=new Map();for(let a of prev)for(let v=1;v<(1<<n);v++)if(!a.includes(v)){let s=span(a.concat(v));mp.set(s.join(","),s)}prev=[...mp.values()];all.push(...prev)}return all}
  function alt(m){let a=Array(m).fill(0);for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)if(rnd(2)){a[i]^=1<<j;a[j]^=1<<i}return a}
  function add(a,b){return a.map((x,i)=>x^b[i])}
  function evalmat(a,s){let v=0;for(let i=0;i<a.length;i++)if((s>>i)&1)v^=a[i];return v}
  function profile(a,H){return H.reduce((p,v,i)=>{let x=a&v;let bit=0;while(x){bit^=1;x&=x-1}return p|(bit<<i)},0)}
  const counts={shiftedClusterPairs:0,projectedCollisionChecks:0,mixedRestrictionChecks:0,goodExtensions:0,directionChecks:0,positiveDefectExtensions:0,nontrivialProjectionChecks:0};
  for(let z=0;z<320;z++){
    const m=5+rnd(3),h=3+rnd(2),basis=Array.from({length:h},()=>alt(m)),T=alt(m),R=2+2*rnd(3);
    const M=Array.from({length:1<<h},(_,l)=>basis.reduce((a,b,i)=>(l>>i)&1?add(a,b):a,Array(m).fill(0)));
    const B=M.map(x=>rank(x)<R),BT=M.map((x,i)=>2*rank(add(x,T))<R?i:-1).filter(x=>x>=0);
    for(let a of BT)for(let b of BT){check(B[a^b],"shifted ball difference");counts.shiftedClusterPairs++}
    let H=Array.from({length:h-1},(_,i)=>1<<i),PB=new Set(B.map((v,i)=>v?profile(i,H):-1).filter(x=>x>=0)),PT=new Set(BT.map(v=>profile(v,H)));
    check(PT.size<=PB.size,"projected translate size");if(BT.length&&PT.size<BT.length)counts.nontrivialProjectionChecks++;
    let nu=Array(1<<H.length).fill(0);for(let i=0;i<30+rnd(20);i++)nu[profile(rnd(1<<h),H)]++;
    const D=nu.reduce((s,x)=>s+x*x,0);let total=0;for(let v of PT){let c=nu.reduce((s,x,i)=>s+x*nu[i^v],0);check(c<=D,"shifted collision");total+=c;counts.projectedCollisionChecks++}check(total<=PT.size*D,"union collision");
  }
  for(let z=0;z<4000;z++){
    const k=2+rnd(5),j=1+rnd(5),m=4+rnd(8);
    const cols=Array.from({length:j},()=>Array.from({length:k},()=>rnd(1<<m)));
    const full=rank(cols.flat());let c=0,out=[];
    for(let i=0;i<j;i++){let H=span(Array.from({length:rnd(k+1)},()=>rnd(1<<k)));let dim=Math.round(Math.log2(H.length));c+=k-dim;for(let v of H)out.push(evalmat(cols[i],v))}
    check(rank(out)>=full-c,"mixed restriction rank");counts.mixedRestrictionChecks++;
  }
  const subsK=subspaces(3,3);
  for(let z=0;z<120;z++){
    const m=7,k=3,d=2,R=2+2*rnd(2),basis=Array.from({length:k},()=>alt(m));
    if(z%3===0)basis[0]=Array(m).fill(0);
    const M=Array.from({length:1<<k},(_,l)=>basis.reduce((a,b,i)=>(l>>i)&1?add(a,b):a,Array(m).fill(0)));
    const B=M.map(x=>rank(x)<R),ell=Math.max(...subsK.filter(a=>a.every(v=>B[v])).map(a=>Math.round(Math.log2(a.length))));
    const A=span([1,2]),J=D=>span(D.flatMap(s=>basis.map(a=>evalmat(a,s))));
    const dsA=subspaces(2,2),good=dsA.every(D=>Math.log2(J(D).length)>=(k-ell)*Math.log2(D.length));
    if(!good)continue;
    for(let v=4;v<(1<<m);v++){
      let bad=false;for(let D of dsA.filter(D=>D.length<=2)){let J0=J(D);for(let u of A)for(let l=1;l<(1<<k);l++)if(!B[l]&&J0.includes(evalmat(M[l],v^u)))bad=true}
      if(bad)continue;counts.goodExtensions++;if(ell>0&&ell<k)counts.positiveDefectExtensions++;
      const vs=[1,2,v];for(let D of subspaces(3,d)){let Z=D.map(s=>evalmat(vs,s));check(Math.log2(J(Z).length)>=(k-ell)*Math.log2(Z.length),"new good direction");counts.directionChecks++}
    }
  }
  check(counts.goodExtensions>0&&counts.positiveDefectExtensions>0&&counts.nontrivialProjectionChecks>0,"nonvacuous coverage");
  return counts;
}
console.log(JSON.stringify(audit()));
