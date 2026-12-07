'use strict';
function choose(a,k){
  if(k===0)return [[]];
  return a.flatMap((v,i)=>choose(a.slice(i+1),k-1).map(xs=>[v,...xs]));
}
function perm(a,k=a.length){
  if(!k)return [[]];
  return a.flatMap((v,i)=>perm(a.filter((_,j)=>j!==i),k-1).map(z=>[v,...z]));
}
const range=n=>Array.from({length:n},(_,i)=>i);
const tr=Array.from({length:8},(_,n)=>choose(range(n),3));
const ix=tr.map(xs=>new Map(xs.map((e,i)=>[e.join(','),i])));
const pos=(n,e)=>ix[n].get(e.slice().sort((a,b)=>a-b).join(','));
function inducedmap(n,v){return tr[v.length].map(e=>pos(n,e.map(i=>v[i])))}
function bits(m,n){return tr[n].map((_,i)=>Math.floor(m/2**i)%2)}
function restrict(b,map){let m=0;for(let t=0;t<map.length;t++)m+=b[map[t]]*2**t;return m}
function relabel(m,n,q){return restrict(bits(m,n),inducedmap(n,q))}
function tetra(b,n){return choose(range(n),4).some(s=>choose(s,3).every(e=>b[pos(n,e)]))}
function census(){
  const n=7,A=[0,1,2],B=[3,4],C=[5,6],P=[A,B,C];
  const base=A.flatMap(x=>B.flatMap(y=>C.map(z=>2**pos(n,[x,y,z])))).reduce((s,x)=>s+x,0);
  const qmaps=[];
  for(const a of perm(A))for(const b of perm(B))for(const c of perm(C))for(const swapped of [false,true])
    qmaps.push(inducedmap(7,[...a,...(swapped?c:b),...(swapped?b:c)]));
  const quads=choose(range(n),4).map(s=>choose(s,3).map(e=>pos(n,e)));
  const groups=[];
  for(let j=0;j<3;j++)for(const pair of choose(P[j],2)){
    let opts=[0];for(const part of P.filter((_,i)=>i!==j))
      for(let mask=1;mask<2**part.length;mask++)opts.push(part.reduce((s,v,i)=>s+((mask>>i)&1)*2**pos(n,[...pair,v]),0));
    groups.push(opts);
  }
  groups.push([0,2**pos(n,A)]);
  let candidates=0,valid=0;const seen=new Set(), reps=[];
  function visit(i,m){
    if(i<groups.length){for(const a of groups[i])visit(i+1,m+a);return}
    candidates++;const b=bits(m,n);
    if(quads.some(q=>q.every(a=>b[a])))return;
    valid++;if(seen.has(m))return;
    const orbit=new Set(qmaps.map(q=>restrict(b,q)));
    for(const k of orbit)seen.add(k);
    reps.push({mask:Math.min(...orbit),orbit:orbit.size});
  }
  visit(0,base);
  if(candidates!==83006||valid!==seen.size||valid!==reps.reduce((s,x)=>s+x.orbit,0))throw Error('marked orbit partition failed');
  return {base,group:qmaps.length,candidates,valid,reps:reps.sort((a,b)=>a.mask-b.mask)};
}
if(typeof module!=='undefined')module.exports={choose,perm,range,tr,ix,pos,inducedmap,bits,restrict,relabel,tetra,census};
