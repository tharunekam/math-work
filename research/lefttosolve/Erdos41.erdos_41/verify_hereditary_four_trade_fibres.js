"use strict";
function verifyHereditaryFourTradeFibres(){
"use strict";
const out={donors:0,triples:0,lateComparisons:0,properLate:0,roleChecks:0,matchingChecks:0,nativeExclusions:0,oldComparisons:0,oldOffsetBounds:0,weightedCases:0,weightedPairs:0,positiveSupportResiduals:0,fibreRecords:0,nonSingletonFibres:0,largeFibres:0,colouredFibres:0,rectangleChecks:0,plantedBlocks:0,assignedRecords:0,reuseRejections:0,oldConflictChecks:0,loadChecks:0,lateRestrictions:0};
const assert=(v,m)=>{if(!v)throw Error(m)};
const key=x=>x.toString(), abs=x=>x<0n?-x:x;
function verifyB3(A){
 const set=new Set(); assert(new Set(A.map(key)).size===A.length,"distinct sites");
 for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){
  const s=key(A[i]+A[j]+A[k]); assert(!set.has(s),"B3");set.add(s);out.triples++;
 }
 out.donors++;
}
function nativeGaps(A){const D=new Set();for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)D.add(key(abs(A[i]-A[j])));return D}
function labels(P,Q,sgn){const a=[];for(const p of P)for(const q of Q)a.push({p,q,v:p+sgn*q});assert(new Set(a.map(t=>key(t.v))).size===a.length,"labels injective");return a}
function record(a,b){if(a.v<b.v)[a,b]=[b,a];return {a,b,u:a.v-b.v,roles:[a.p,a.q,b.p,b.q]}}
function proper(r){return r.a.p!==r.b.p&&r.a.q!==r.b.q}
function checkRoles(rows){
 const ss=[new Set(),new Set(),new Set(),new Set()];
 for(const r of rows)for(let k=0;k<4;k++){const x=key(r.roles[k]);assert(!ss[k].has(x),"projection");ss[k].add(x);out.roleChecks++}
}
function disjoint(rows){
 const used=new Set(),sel=[];
 for(const r of rows){if(r.roles.some(x=>used.has(key(x))))continue;sel.push(r);for(const x of r.roles)used.add(key(x))}
 assert(sel.length*5>=rows.length,"matching /5");out.matchingChecks++;return sel;
}
function compareLate(L,D){
 const f=new Map(),g=new Set();
 for(let i=0;i<L.length;i++)for(let j=0;j<i;j++){
  const r=record(L[i],L[j]),u=key(r.u);out.lateComparisons++;assert(r.u>0n,"distinct sums");
  if(!proper(r)){g.add(u);continue}
  out.properLate++;assert(!D.has(u),"proper offset native exclusion");out.nativeExclusions++;
  if(!f.has(u))f.set(u,[]);f.get(u).push(r)
 }
 for(const [u,rs] of f){checkRoles(rs);assert(!g.has(u),"proper/nonproper offset incompatible");disjoint(rs)}
 return {f,g};
}
function testOld(T,sigma,late,D,oldM){
 const fOld=new Map(),{f,g}=late;
 for(let i=0;i<T.length;i++)for(let j=0;j<i;j++){
  const r=record(T[i],T[j]),u=key(r.u);out.oldComparisons++;
  assert(!g.has(u),"old difference has no nonproper late comparison");
  if(!proper(r)){assert(!f.has(u),"old-sharing edge cannot be proper late");continue}
  assert(!D.has(u),"old proper difference nonnative");
  if(!fOld.has(u))fOld.set(u,[]);fOld.get(u).push(r)
  if(sigma===1n){const p=r.b.p,q=r.b.q,pp=r.a.p,qq=r.a.q;assert((pp-q)-(p-qq)===r.u,"crossed minus rectangle");out.rectangleChecks++}
 }
 for(const [u,rs] of fOld){checkRoles(rs);assert(rs.length<=oldM,"automatic old offset cap");out.oldOffsetBounds++}
}
function testWeighted(T,L,late,variant){
 const w=T.map((t,i)=>BigInt(variant===0?1:variant===1?1+(i*7)%5:i%4===0?0:1+(i*3)%7));
 const S=w.reduce((a,b)=>a+b,0n),Q=w.reduce((a,b)=>a+b*b,0n),K=BigInt(L.length);
 if(S===0n||!K)return;
 const C=new Map(),fibres=new Map();
 for(let i=0;i<T.length;i++)for(let j=0;j<L.length;j++){
  const t=T[i],l=L[j],v=key(t.v+l.v);C.set(v,(C.get(v)||0n)+w[i]);
  if(!fibres.has(v))fibres.set(v,[]);fibres.get(v).push({roles:[t.p,t.q,l.p,l.q],colour:(i+2*j+variant)%3});out.fibreRecords++
 }
 let E=0n;for(const v of C.values())E+=v*v;
 let pairs=0n;for(let i=0;i<T.length;i++)for(let j=0;j<i;j++){
  const u=key(abs(T[i].v-T[j].v)),n=BigInt(late.f.get(u)?.length||0);pairs+=w[i]*w[j]*n;out.weightedPairs++;
 }
 assert(E===K*Q+2n*pairs,"exact weighted identity");
 const B=BigInt(C.size);assert(B*E>=K*K*S*S,"Cauchy");
 if(K*K*S*S>B*K*Q)out.positiveSupportResiduals++;
 const vals=[...T.map(t=>t.v)],ls=L.map(l=>l.v);
 const max=a=>a.reduce((x,y)=>x>y?x:y),min=a=>a.reduce((x,y)=>x<y?x:y);
 const interval=max(vals)-min(vals)+max(ls)-min(ls)+1n;assert(interval>=B&&interval*E>=K*K*S*S,"physical interval Cauchy");
 let small=0,smallUncol=0,total=T.length*L.length;
 for(const rs of fibres.values()){
  checkRoles(rs);if(rs.length>1)out.nonSingletonFibres++;if(rs.length>=3)out.largeFibres++;
  if(BigInt(4*rs.length)*B<BigInt(total))smallUncol+=rs.length;
  for(let c=0;c<3;c++){const rr=rs.filter(r=>r.colour===c);if(!rr.length)continue;out.colouredFibres++;if(BigInt(12*rr.length)*B<BigInt(total))small+=rr.length}
 }
 assert(4*small<=total&&4*smallUncol<=total,"small fibre mass");
 out.weightedCases++;
}
function testBlock(A,P,Q,X,Y,restricted,caseId){
 const all=labels(X,Y,1n);
 const L=restricted||all.filter((_,i)=>(i+caseId)%5!==0);
 if(L.length!==all.length)out.lateRestrictions++;
 const D=nativeGaps(A),late=compareLate(L,D);
 const Tplus=labels(P,Q,1n),Tminus=labels(P,Q,-1n),m=Math.min(P.length,Q.length);
 for(const [T,sgn] of [[Tplus,1n],[Tminus,-1n]]){
  testOld(T,sgn,late,D,m);
  for(let v=0;v<3;v++)testWeighted(T.filter((_,i)=>v===0||(i+v)%5!==0),L,late,v)
 }
 return {L,late,Tplus,Tminus};
}
for(const p of [11,17,23,29,31,37,43]){
 const B=BigInt(3*p),P0=BigInt(p);
 const A=Array.from({length:p},(_,i)=>{let x=BigInt(i);return 1n+x+B*(x*x%P0)+B*B*(x*x*x%P0)});
 verifyB3(A);
 const P=[],Q=[],X=[],Y=[];for(let i=0;i<p;i++)[P,Q,X,Y][(i*3+1)%4].push(A[i]);
 testBlock(A,P,Q,X,Y,null,p);
}
// Exact positive sparse model: eight common-fibre groups in each of two blocks.
let power=1n;const next=()=>{power*=32n;return power};
const P=Array.from({length:4},next),Q=Array.from({length:4},next),A=[...P,...Q],blocks=[];
for(let block=0;block<2;block++){
 const X=[],Y=[],L=[];
 for(let g=0;g<8;g++){
  const xx=Array.from({length:4},next),c=next();
  for(let i=0;i<4;i++){const x=xx[i],y=c-P[i]-Q[i]-x;assert(y>0n,"positive plant");X.push(x);Y.push(y);L.push({p:x,q:y,v:x+y});A.push(x,y)}
 }
 blocks.push({X,Y,L});
}
verifyB3(A);
const matchingPairs=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
for(let b=0;b<blocks.length;b++){
 const {X,Y,L}=blocks[b];
 const data=testBlock(A,P,Q,X,Y,L,b);
 out.plantedBlocks++;
 const required=[];
 for(const matching of matchingPairs)for(const [i,j] of matching){
  const s={p:P[i],q:Q[i],v:P[i]+Q[i]},t={p:P[j],q:Q[j],v:P[j]+Q[j]};
  const s2={p:P[i],q:Q[j],v:P[i]-Q[j]},t2={p:P[j],q:Q[i],v:P[j]-Q[i]};
  for(const [a,d,sgn] of [[s,t,1n],[s2,t2,-1n]]){
   const r=record(a,d);assert(r.u===abs(t.v-s.v),"crossed offset");required.push({r,sgn,sites:new Set(r.roles.map(key))})
  }
 }
 const used=new Map(),assigned=[],offsetCount=new Map(),loadCap=1;
 for(const req of required){
  const u=key(req.r.u);offsetCount.set(u,(offsetCount.get(u)||0)+1);assert(offsetCount.get(u)<=2*P.length,"both signs automatic bound");
  const cand=disjoint(data.late.f.get(u)||[]);let chosen=null;
  for(const c of cand){
   const collision=assigned.some(z=>z.c===c||([...req.sites].some(x=>z.req.sites.has(x))&&c.roles.some(x=>z.c.roles.includes(x))));
   const overload=c.roles.some(x=>(used.get(key(x))||0)>=loadCap);
   if(collision||overload){out.reuseRejections++;continue}
   chosen=c;break;
  }
  assert(chosen,"positive greedy assignment");const a=req.r.b,d=req.r.a;const x=chosen.a,y=chosen.b;
  const lhs=req.sgn===1n?a.p+a.q+x.v:a.p+d.q+x.v;
  const rhs=req.sgn===1n?d.p+d.q+y.v:d.p+a.q+y.v;
  assert(lhs===rhs,"actual four-trade");assert(new Set([...req.r.roles,...chosen.roles].map(key)).size===8,"eight sites");
  for(const z of assigned)if([...req.sites].some(t=>z.req.sites.has(t))){assert(!chosen.roles.some(x=>z.c.roles.includes(x)),"old conflict");out.oldConflictChecks++}
  for(const x of chosen.roles){const k=key(x);used.set(k,(used.get(k)||0)+1);assert(used.get(k)<=loadCap,"load");out.loadChecks++}
  assigned.push({req,c:chosen});out.assignedRecords++;
 }
}
assert(out.positiveSupportResiduals>0&&out.largeFibres>0&&out.assignedRecords===24&&out.reuseRejections>0,"positive coverage");
return out;
}
console.log(JSON.stringify(verifyHereditaryFourTradeFibres()));
