"use strict";
function audit() {
 const C=(n,k)=>{if(n<k)return 0;let z=1;for(let i=1;i<=k;i++)z=z*(n-i+1)/i;return z};
 const comb=(n,k)=>{let a=[];function rec(i,v){if(v.length===k){a.push(v);return}for(let j=i;j<=n-k+v.length;j++)rec(j+1,[...v,j])}rec(0,[]);return a};
 const bit=(x,i)=>Number(x>>BigInt(i)&1n), unit=i=>1n<<BigInt(i);
 const rankBasis=rows=>{let p=new Map();for(let x of rows)while(x){let i=x.toString(2).length-1;if(p.has(i))x^=p.get(i);else{p.set(i,x);break}}return p};
 const rank=rows=>rankBasis(rows).size;
 const nullspace=(rows,n)=>{let p=rankBasis(rows),v=[];for(let j=0;j<n;j++)if(!p.has(j)){let x=unit(j);for(let i=0;i<n;i++)if(p.has(i)){let y=p.get(i)&x,par=0;while(y){y&=y-1n;par^=1}if(par)x|=unit(i)}v.push(x)}return v};
 const support=(x,n)=>Array.from({length:n},(_,i)=>i).filter(i=>bit(x,i));
 let seed=20261208;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 const counts={graphs4:0,digraphs3:0,arbitraryP:0,incidenceP:0,rawRankChecks:0,quotientEquations:0,starRestrictions:0,extensionChecks:0,prolongationEquations:0,maxH:0,maxR:0};
 function graph4(a){let [ab,ac,ad,bc,bd,cd]=a;let bad=(ab||cd)&&(ac||bd)&&(ad||bc);
 let st=ab&&ac&&ad||ab&&bc&&bd||ac&&bc&&cd||ad&&bd&&cd;
 let tr=ab&&ac&&bc||ab&&ad&&bd||ac&&ad&&cd||bc&&bd&&cd;
 return !!bad===!!(st||tr)}
 function digraph3(a){let [ab,ac,ba,bc,ca,cb]=a;let bad=(ab||ac)&&(ba||bc)&&(ca||cb);
 let cyc=ab&&bc&&ca||ac&&cb&&ba;
 let fork=ab&&ba&&(ca||cb)||ac&&ca&&(ba||bc)||bc&&cb&&(ab||ac);
 return !!bad===!!(cyc||fork)}
 for(let i=0;i<64;i++){let a=Array.from({length:6},(_,j)=>!!(i>>j&1));if(!graph4(a)||!digraph3(a))throw Error("local graph criterion");counts.graphs4++;counts.digraphs3++}
 function space(r){
  // Order edges by sum of powers of 2; this is a multiplicative order on
  // disjoint products and restricts to neighbor order on every star.
  const edges=comb(r,2).sort((a,b)=>(2**a[0]+2**a[1])-(2**b[0]+2**b[1])), m=edges.length;
  const ei=new Map(edges.map((e,i)=>[e.join(),i])), tris=comb(r,3), quads=comb(r,4), ks=[...tris,...quads], ki=new Map(ks.map((e,i)=>[e.join(),i]));
  const ed=(a,b)=>ei.get([Math.min(a,b),Math.max(a,b)].join());
  const lab=edges.map((e,i)=>edges.map((f,j)=>i===j?0n:unit(ki.get([...new Set([...e,...f])].sort((a,b)=>a-b).join()))));
  const inc=x=>edges.reduce((z,[i,j],k)=>z|(bit(x,i)&&bit(x,j)?unit(k):0n),0n);
  const triMask=(unit(tris.length)-1n);
  function check(P,raw=false){
   let h=rank(P),q=nullspace(P,m),qp=rankBasis(q);
   if(q.length!==m-h||qp.size!==q.length)throw Error("annihilator dimension");
   for(let a of P)for(let b of q){let z=a&b,p=0;while(z){z&=z-1n;p^=1}if(p)throw Error("annihilator not orthogonal")}
   let A=new Set(Array.from({length:m},(_,i)=>i).filter(i=>!qp.has(i)));
   if(A.size!==h)throw Error("missing pivot graph");
   const D=Array.from({length:r},(_,v)=>{
    let ne=Array.from({length:r},(_,u)=>u).filter(u=>u!==v);
    let p=P.map(x=>ne.reduce((z,u,j)=>z|(bit(x,ed(v,u))?unit(j):0n),0n));
    let basis=rankBasis(p);counts.starRestrictions++;
    return new Set([...basis.keys()].map(j=>ne[j]));
   });
   let Tbad=tris.filter(t=>t.every(v=>t.some(u=>D[v].has(u)))).length;
   let Sbound=Math.floor(D.reduce((z,s)=>z+C(r-1,2)-C(r-1-s.size,2),0)/3);
   let Qbad=quads.filter(([a,b,c,d])=>(A.has(ed(a,b))||A.has(ed(c,d)))&&(A.has(ed(a,c))||A.has(ed(b,d)))&&(A.has(ed(a,d))||A.has(ed(b,c)))).length;
   let aTri=tris.filter(t=>comb(3,2).every(([i,j])=>A.has(ed(t[i],t[j])))).length;
   let aStar=Array.from({length:r},(_,v)=>C(edges.filter((e,i)=>A.has(i)&&e.includes(v)).length,3)).reduce((x,y)=>x+y,0);
   let qSupports=q.map(x=>support(x,m)), rows=[];
   for(let i=0;i<q.length;i++)for(let j=i+1;j<q.length;j++){let z=0n;for(let a of qSupports[i])for(let b of qSupports[j])z^=lab[a][b];rows.push(z)}
   counts.quotientEquations+=rows.length;
   let I=ks.length-rank(rows), I4=quads.length-rank(rows.map(x=>x&~triMask)), I3=I-I4;
   let d=h*m-h*(h+1)/2;
   if(I4>Qbad||I3>Tbad||I3>Sbound||I>Tbad+Qbad||I>Math.min(Tbad,Sbound)+Qbad||Qbad>aStar+(r-3)*aTri||3*Qbad>d||Tbad>2*r*h*h)throw Error(JSON.stringify({r,h,I,I4,I3,Qbad,Tbad,Sbound,d,aTri,aStar}));
   if(raw){
    const pp=comb(m,2),polar=(a,b)=>pp.reduce((z,[i,j],k)=>z|((bit(a,i)*bit(b,j)^bit(a,j)*bit(b,i))?unit(k):0n),0n);
    const K=ks.map((_,k)=>pp.reduce((z,[i,j],l)=>z|(lab[i][j]===unit(k)?unit(l):0n),0n));
    let wp=P.flatMap(p=>Array.from({length:m},(_,i)=>polar(p,unit(i))));
    if(rank(wp)!==d||K.length+d-rank([...K,...wp])!==I)throw Error("independent polar rank");
    counts.rawRankChecks++;
   }
   counts.maxR=Math.max(r,counts.maxR);counts.maxH=Math.max(h,counts.maxH);
   return {I,I3,I4,h,Qbad,Tbad,Sbound,d};
  }
  return {r,m,edges,ed,inc,check};
 }
 for(let r=3;r<=8;r++){
  let s=space(r);
  for(let k=0;k<70;k++){
   let n=rand()%(s.m+1),P=Array.from({length:n},()=>Array.from({length:s.m},(_,j)=>((rand()>>>20)&1)?unit(j):0n).reduce((x,y)=>x|y,0n));
   s.check(P,k<8);counts.arbitraryP++;
   let t=rand()%(Math.min(18,2**r)+1),X=Array.from({length:t},()=>BigInt((rand()>>>10)%(2**r)));
   s.check(X.map(s.inc),k<8);counts.incidenceP++;
  }
  // Also test coordinate-supported subspaces, which attain various obstructions.
  for(let h=0;h<=s.m;h++){s.check(Array.from({length:h},(_,i)=>unit(i)),h<3);counts.arbitraryP++}
 }
 // Independent exact prolongation formula when P is supported on s coordinate vertices.
 for(let s=3;s<=6;s++)for(let k=0;k<35;k++){
  let A=space(s),n=rand()%(A.m+1),P=Array.from({length:n},()=>BigInt((rand()>>>5)%(2**A.m)));
  let tri=comb(s,3),Q=nullspace(P,A.m),rows=[];
  for(let v=0;v<s;v++)for(let q of Q){let z=0n;for(let i=0;i<tri.length;i++)if(tri[i].includes(v)){let [a,b]=tri[i].filter(u=>u!==v);if(bit(q,A.ed(a,b)))z|=unit(i)}rows.push(z)}
  let L=tri.length-rank(rows);counts.prolongationEquations+=rows.length;
  let q0=A.check(P).I;
  for(let ext=1;ext<=2;ext++){
   let B=space(s+ext),embed=x=>A.edges.reduce((z,[a,b],i)=>z|(bit(x,i)?unit(B.ed(a,b)):0n),0n);
   let q1=B.check(P.map(embed)).I;
   if(q1!==q0+ext*L||L>C(s,3)||6*L>Math.pow(2*rank(P),1.5)+1e-8)throw Error("prolongation identity");
   counts.extensionChecks++;
  }
 }
 return counts;
}
if(require.main===module)console.log(JSON.stringify(audit()));
module.exports=audit;
