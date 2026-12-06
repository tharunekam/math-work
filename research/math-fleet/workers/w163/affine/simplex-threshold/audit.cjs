"use strict";
function audit(){
 const C2=n=>n*(n-1)/2,C3=n=>n*(n-1)*(n-2)/6,D=n=>n<4?0:C3(n-1),U=n=>C2(n-1);
 const eq=(b,m)=>{if(!b)throw Error(m)};
 let seed=1632026; const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 const rankNum=xs=>{let p=new Map();for(let x of xs){while(x){let k=31-Math.clz32(x);if(!p.has(k)){p.set(k,x);break}x^=p.get(k)}}return p.size};
 const basis=(m,l,prefix=[])=>{let b=prefix.slice();while(b.length<l){let x=rand()>>>(32-m);if(rankNum([...b,x])>b.length)b.push(x)}return b};
 const edge=(a,b)=>a<b?`g:${a},${b}`:`g:${b},${a}`;
 const plane=(a,b,c)=>`t:${[a^b,a^c,b^c].sort((x,y)=>x-y).join(",")}`;
 const tri=(a,b,c)=>[edge(a,b),edge(a,c),edge(b,c)];
 const combos=(n,k)=>{let out=[];function rec(i,x){if(x.length===k){out.push(x);return}for(let j=i;j<n;j++)rec(j+1,[...x,j])}rec(0,[]);return out};
 const rankRows=rows=>{let ids=new Map(),p=new Map();for(const row of rows){let x=0n;for(const key of row){if(!ids.has(key))ids.set(key,ids.size);x^=1n<<BigInt(ids.get(key))}while(x){let k=x.toString(2).length-1;if(!p.has(k)){p.set(k,x);break}x^=p.get(k)}}return p.size};
 function make(a,b,s,diag){
  const A=[0,...a],B=diag?A:[0,...b],n=A.length;
  let old=[],grid=[],only=[],oldS=new Set(),graphS=new Set(),dirs=new Map();
  const t=(L,i,j,k)=>plane(L[i],L[j],L[k]);
  const oldRows=L=>{for(const [i,j,k] of combos(L.length,3))oldS.add(t(L,i,j,k));for(const [i,j,k] of combos(L.length-1,3).map(z=>z.map(x=>x+1)))old.push([t(L,i,j,k),t(L,0,i,j),t(L,0,i,k),t(L,0,j,k)])};
  oldRows(A);if(!diag)oldRows(B);
  const pos=(i,j)=>A[i]^B[j]^s;
  const addEdge=(x,y)=>{eq(x!==y,"loop");const k=edge(x,y);if(!graphS.has(k)){graphS.add(k);dirs.set(x^y,(dirs.get(x^y)||0)+1)}};
  for(let j=0;j<B.length;j++)for(const [i,k] of combos(n,2))addEdge(pos(i,j),pos(k,j));
  for(let i=0;i<n;i++)for(const [j,l] of combos(B.length,2))addEdge(pos(i,j),pos(i,l));
  // Full grid cycle constraints with old labels, independent of the diagonal normal form.
  for(let j=0;j<B.length;j++)for(const [i,k,l] of combos(n,3))grid.push([...tri(pos(i,j),pos(k,j),pos(l,j)),t(A,i,k,l)]);
  for(let i=0;i<n;i++)for(const [j,k,l] of combos(B.length,3))grid.push([...tri(pos(i,j),pos(i,k),pos(i,l)),t(B,j,k,l)]);
  for(const [i,k] of combos(n,2))for(const [j,l] of combos(B.length,2))grid.push([edge(pos(i,j),pos(k,j)),edge(pos(k,j),pos(k,l)),edge(pos(k,l),pos(i,l)),edge(pos(i,l),pos(i,j))]);
  // Projection to graph variables: substitute anchored row/column triangle values for old t.
  const sub=new Map();
  for(const [i,j,k] of combos(n,3))sub.set(t(A,i,j,k),tri(pos(i,0),pos(j,0),pos(k,0)));
  if(!diag)for(const [i,j,k] of combos(B.length,3))sub.set(t(B,i,j,k),tri(pos(0,i),pos(0,j),pos(0,k)));
  for(const row of [...old,...grid])only.push(row.flatMap(k=>sub.get(k)||[k]));
  const rows=[...old,...grid];
  const normal=old.slice();
  if(diag)for(const [i,j,k] of combos(n,3)){const x=s^A[i]^A[j],y=s^A[i]^A[k],z=s^A[j]^A[k];for(const [u,v] of [[x,y],[x,z],[y,z]])normal.push([...tri(s,u,v),t(A,i,j,k)])}
  return {rows,only,normal,oldS,graphS,dirs,span:diag?a:[...a,...b]};
 }
 let single=0,normalChecks=0,pairChecks=0,rankChecks=0,zero=0,positive=0,coincident=0,graphProjection=0;
 const common=(x,y)=>[...x].filter(k=>y.has(k)).length;
 for(const diag of [true,false])for(let a=2;a<=6;a++){
   const l=diag?a-1:2*a-2,m=l+4;
   const rd=diag?D(a)+3*C3(a):2*D(a)+a*a*(a-2)+1;
   const rg=diag?3*C3(a)-U(a):a*a*(a-2)+1-2*U(a);
   for(let it=0;it<40;it++){
      const L=basis(m,l),s=rand()>>>(32-m),A=make(L.slice(0,a-1),L.slice(a-1),s,diag);
      eq(A.oldS.size===(diag?C3(a):2*C3(a)),"old support");
      eq(A.graphS.size===(diag?(a-1)*C2(a):a*a*(a-1)),"edge count");
      for(const count of A.dirs.values())eq(count===(diag?a-1:a),"direction multiplicity");
      eq(rankRows(A.rows)===rd,"joint rank");eq(rankRows(A.only)===rg,"projected graph rank");single++;graphProjection++;
      if(diag){eq(rankRows(A.normal)===rd&&rankRows([...A.rows,...A.normal])===rd,"normal form");normalChecks++}
      // Force some shared directions, then choose arbitrary extensions and translations.
      const forced=it%(l+1),M=basis(m,l,L.slice(0,forced)),t=(it%7===0)?s:rand()>>>(32-m);
      const B=make(M.slice(0,a-1),M.slice(a-1),t,diag);
      const h=2*l-rankNum([...L,...M]),o=common(A.oldS,B.oldS),g=common(A.graphS,B.graphS);
      const inW=x=>rankNum([...M,x])===l;
      const classes=diag?[L]:[L.slice(0,a-1),L.slice(a-1)];
      let boundO=0,boundG=0,totalH=0;
      for(const cls of classes){const roots=[],v=[0,...cls];let oldCount=0;for(const [i,j] of combos(v.length,2))if(inW(v[i]^v[j]))roots.push(v[i]^v[j]);for(const [i,j,k] of combos(v.length,3))if(inW(v[i]^v[j])&&inW(v[i]^v[k]))oldCount++;const h0=rankNum(roots);totalH+=h0;eq(roots.length<=C2(h0+1)&&oldCount<=C3(h0+1),"root partition");boundO+=C3(h0+1);boundG+=(diag?a-1:a)*C2(h0+1)}
      eq(totalH<=h&&o<=boundO&&g<=boundG,"common support");
      eq(3*(o+g)<=2*h*a*a&&2*g<=h*a*a,"quadratic support");
      const rjoint=rankRows([...A.rows,...B.rows]),rgraph=rankRows([...A.only,...B.only]);
      eq(2*rd-rjoint<=o+g&&2*rg-rgraph<=g,"joint-rank correlation");
      if(h===0){eq(rjoint===2*rd&&rgraph===2*rg,"independence");zero++}else positive++;
      if(h===l)coincident++;
      pairChecks++;rankChecks+=2;
   }
 }
 return {single,normalChecks,graphProjection,pairChecks,rankChecks,zero,positive,coincident};
}
console.log(JSON.stringify(audit()));
