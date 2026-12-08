'use strict';
const R=require('./radial-fields.js'),V=require('./rank-three.js'),F=require('../centered-square/full-seed.js'),B=require('../four-six-ruler/observer-bank.js'),
 D=require('../four-six-ruler/double-seed-projection.js'),G=require('../four-six-ruler/double-real.js'),A=require('../four-six-ruler/low-intersections.js'),E=require('../four-six-ruler/real-field.js');const P=B.P,{add,sub,sc,mul}=F;
function gradeCurve(z,h0,bank){
 const {L,M}=R.forms(z,true,V.encode),nil=I=>I[0]<=0n&&I[1]>=0n;
 function run(h){try{
  const memo=new Map(),tests=new Map(),points=new Map(),sites=[];
  function ident(p){if(!p.length)return true;if(p.length===1)return false;const k=p.join();if(memo.has(k))return memo.get(k);
   const g=D.gcd(h,p);if(g.length>1&&g.join()!==h.join()){const e=Error('factor decomposition');e.factor=g;throw e;}
   const b=g.length>1;memo.set(k,b);return b;}
  if(L.some(ident)||L.some((p,i)=>L.slice(0,i).some(t=>ident(sub(p,t)))))return [{excluded:true}];
  function put(p){const q=P.primitiveZ(p);if(q.length>1)tests.set(q.join(),q);}
  for(let r=0;r<8;r++){if(ident(sub(L[r],[M.D])))continue;const m=add(L[r],[M.D]),target=sc(mul(L[r],M.H),4n*M.D);
   for(const a of L)for(const b of L){const X=sub(m,a),Y=sub(m,b);if(ident(sub(sc(Y,M.a),mul(M.C,X)))||ident(sub(sc(X,M.a),mul(M.C,Y))))continue;
    const requirements=[[sub(M.metric(X,Y),target)],L.map(q=>sub(add(m,X),q)),L.map(q=>sub(add(m,Y),q))],missing=requirements.filter(g=>!g.some(ident)).map(g=>g.filter(p=>p.length>1)).sort((a,b)=>a.length-b.length);
    if(missing.length){for(const p of missing[0])put(p);}else sites.push({r,X,Y});}}
  for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const a=sites[i],b=sites[j],v=M.metric(sub(a.X,b.X),sub(a.Y,b.Y)),eq=L.map(k=>sub(v,sc(mul(k,M.H),4n*M.D)));if(!eq.some(ident))for(const q of eq)put(q);}
  const generic=R.grade(L,M,ident,()=>true);if(generic.hit)throw Error('unresolved persistent clique');
  let boxes=0,accepted=0,max=generic.n;const hits=[];for(const q of tests.values()){const u=A.res(B.decode(h),B.decode(q)),v=A.res(B.decode(D.swap(h)),B.decode(D.swap(q)));if(!u.length||!v.length)continue;
   for(const p of bank.roots(u))for(const s of bank.roots(v)){boxes++;if(!nil(G.at(h,p.I,s.I))||!nil(G.at(q,p.I,s.I)))continue;const key=[p.k,p.I,s.k,s.I].join('|');if(points.has(key))continue;points.set(key,true);accepted++;
    const g=R.grade(L,M,E.evaluator(p,s),k=>G.at(k,p.I,s.I)[1]>0n);max=Math.max(max,g.n);if(g.hit)hits.push([p.p.map(String),p.I.map(String),s.p.map(String),s.I.map(String)]);}}
  return [{curve:B.decode(h).map(v=>v.map(String)),generic:generic.n,tests:tests.size,boxes,accepted,max,hits}];
 }catch(e){if(!e.factor)throw e;return [...run(e.factor),...run(P.divZ(h,e.factor))];}}
 return run(P.primitiveZ(h0));
}
module.exports={gradeCurve};
