// node face_localization.js
"use strict";
const check=(p,s)=>{if(!p)throw Error(s);};
function bits(x){let c=0;for(;x;x&=x-1)++c;return c;}
const range=n=>Array.from({length:n},(_,i)=>i);
function grid(n){
  const N=1<<n, full=N-1, F=[],ids=new Map();
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++){
    const move=(1<<i)|(1<<j);if(move&x)continue;
    const key=move*N+x;ids.set(key,F.length);F.push({move,x,i,j,vertices:[x,x^(1<<i),x^(1<<j),x^move]});
  }
  const partners=F.map(({i,j,move,x})=>range(n).map(k=>{
    const bit=1<<k;if(move&bit)return [];
    const parallel=ids.get(move*N+(x^bit)),values=[parallel];
    for(const lose of [i,j])for(const val of [0,1]){
      const m=(move^(1<<lose))|bit,base=(x&~bit)|(val<<lose);
      values.push(ids.get(m*N+base));
    }
    check(values.every(Number.isInteger)&&new Set(values).size===5,"three-prism indexing");
    return values;
  }));
  return {n,N,full,F,partners};
}
function inspect(grid,sels,count,requireCap){
  const {F,partners,full,n}=grid, used=new Set(sels);
  const cap=Math.max(0,...count);
  if(requireCap)check(cap<=2,"incidence cap");
  if(!sels.every(f=>partners[f].every(row=>!row.length||row.some(g=>used.has(g)))))return null;
  let closest=0,pivots=0,maxMinGap=0,hasDisjoint=false,minSpan=n+1;
  for(const g of sels){
    const sep=sels.filter(f=>!(F[f].move&F[g].move));
    if(!sep.length)continue;
    hasDisjoint=true;
    const gap=f=>(F[f].x^F[g].x)&full&~(F[f].move|F[g].move);
    const d=Math.min(...sep.map(f=>bits(gap(f))));
    maxMinGap=Math.max(maxMinGap,d);minSpan=Math.min(minSpan,4+d);
    for(const f of sep)if(bits(gap(f))===d){
      ++closest;
      const x=F[f].x|(F[f].move&~F[g].x);
      check(count[x]>=d+1,"far-corner incidence");
      const chosen=new Set([f]);
      for(let k=0;k<n;k++)if(gap(f)&(1<<k)){
        const q=partners[f][k].find(q=>used.has(q)&&(F[q].move&(1<<k))&&F[q].vertices.includes(x));
        check(q!==undefined&&!chosen.has(q),"distinct local witness");
        chosen.add(q);++pivots;
      }
    }
  }
  let inter=full;for(const f of sels)inter&=F[f].move;
  if(cap<=2&&sels.length&&!hasDisjoint)check(inter!==0,"triangle collapse");
  if(hasDisjoint)check(minSpan<=cap+2,"bounded witness span");
  return {closest,pivots,hasDisjoint,common:Boolean(inter),cap,maxMinGap,minSpan};
}
function boundedFamilies(n){
  const G=grid(n),count=range(G.N).map(()=>0),selected=[];
  let tested=0,withPartners=0,withDisjoint=0,commonNonempty=0,closest=0;
  function dfs(j){
    if(j===G.F.length){
      ++tested;const h=inspect(G,selected,count,n===4);
      if(h){++withPartners;withDisjoint+=Number(h.hasDisjoint);commonNonempty+=Number(selected.length>0&&h.common);closest+=h.closest;}
      return;
    }
    dfs(j+1);
    const v=G.F[j].vertices;
    if(n===4&&v.some(x=>count[x]===2))return;
    selected.push(j);for(const x of v)++count[x];dfs(j+1);for(const x of v)--count[x];selected.pop();
  }
  dfs(0);
  return {n,tested,withPartners,withDisjoint,commonNonempty,closest};
}
function patchExample(n,mode){
  const G=grid(n),{N,full,F}=G,sgn=range(N).map(()=>0),removed=new Set();
  const axes=mode==="fixed" ? [[0,[2,3],0],[2,[0,1],1]] : [[0,[2],0],[2,[0],1]];
  const sign=(x,i)=>bits(x&((1<<i)-1))&1?-1:1;
  function set(x,s){check(sgn[x]===0||sgn[x]===s,"patch switch conflict");sgn[x]=s;}
  function getEdge(x,i){return i*N+(x&~(1<<i));}
  const patches=[];
  for(const [i,T,high] of axes){
    const tangent=(1<<i)|T.reduce((a,j)=>a|(1<<j),0), outside=full&~tangent;
    const patch=range(N).filter(x=>(x&outside)===(high?outside:0));
    patches.push({i,T,high,tangent,outside,patch});
    for(const x of patch)if(!(x&(1<<i))){
      set(x,1);set(x^(1<<i),sign(x,i));removed.add(getEdge(x,i));
    }
    for(const x of patch)for(const j of range(n))if(outside&(1<<j)){
      set(x^(1<<j),-sgn[x]*sign(x,j));
    }
  }
  for(let x=0;x<N;x++)if(!sgn[x])sgn[x]=1;
  const retained=(x,i)=>Number(!removed.has(getEdge(x,i))&&sgn[x]*sgn[x^(1<<i)]*sign(x,i)>0);
  const selected=[],count=range(N).map(()=>0);
  for(const [f,{x,i,j,move,vertices}] of F.entries()){
    const c=retained(x,i)+retained(x,j)+retained(x^(1<<i),j)+retained(x^(1<<j),i);
    check(c===0||c===1||c===3,"patch face sizes");
    const forced=patches.some(p=>(move&(1<<p.i))&&(move&p.outside)&&
      vertices.some(v=>(v&p.outside)===(p.high?p.outside:0)));
    check((c===0)===forced,"patch empty boundary");
    if(!c){selected.push(f);for(const v of vertices)++count[v];}
  }
  const h=inspect(G,selected,count,false);
  check(h&&h.hasDisjoint,"missing patch pair");
  if(mode==="global")check(h.cap===n-2&&h.minSpan===n,"global sharp span");
  else{
    const target=F.findIndex(q=>q.i===2&&q.j===3&&q.x===(full&~12));
    check(selected.includes(target),"fixed target not empty");
    const disjoint=selected.filter(f=>!(F[f].move&12));
    check(disjoint.length>0&&disjoint.every(f=>bits((F[f].x^F[target].x)&full&~(F[f].move|12))===n-4),"fixed sharp span");
    check(h.cap===n-3&&h.maxMinGap===n-4,"fixed cap");
  }
  return {n,mode,edgesDeleted:removed.size,empty:selected.length,incidence:h.cap,minSpan:h.minSpan,
    maxFixedSpan:4+h.maxMinGap,farCornerPivots:h.pivots};
}
console.log(JSON.stringify({abstractFamilies:[2,3,4].map(boundedFamilies),globalSharp:[5,6,7,8,9,10].map(n=>patchExample(n,'global')),fixedSharp:[7,8,9,10].map(n=>patchExample(n,'fixed'))},null,2));
