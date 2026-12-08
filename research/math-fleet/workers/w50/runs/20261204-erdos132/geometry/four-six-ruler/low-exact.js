'use strict';
const B=require('./observer-bank.js'),D=require('./double-real.js'),L=require('./low-real.js'),{evaluator}=require('./real-field.js');
const {over,neg,radical}=require('../six-higher-model-nine-real-census.js'),{divide,square}=require('../six-higher-model-one-real-intervals.js');
const nil=I=>I[0]<=0n&&I[1]>=0n,ratio=(a,b)=>b[0]>0n?divide(a,b):neg(divide(a,neg(b)));
function atShape(ctx,U,V){
 const {src,forms,geom}=ctx,val=L.table(U.I,V.I),zero=evaluator(U,V),coords=new Map(),ids=new Map(),known=[],sites=[],seen=new Set();
 const lookup=new Map(src.forms.map((p,i)=>[p.k,i]));
 function tag(i){if(ids.has(i))return ids.get(i);const [a,b]=forms[i],I=ratio(val(a),val(b));let j=known.findIndex(k=>over(k.I,I)&&zero(B.cross(src.forms[i],src.forms[k.i])));
  if(j<0){j=known.length;known.push({i,I});}ids.set(i,j);return j;}
 const base=Array.from({length:6},(_,i)=>tag(i));if(new Set(base).size!==6)throw Error('ineligible pin shape');
 for(const [i,row]of src.rows.entries()){const [X,D,H]=geom[i],d=val(D),n=val(H);if(n[1]<=0n||nil(n)&&zero(row.H))continue;
  const A=row.spokes.map(t=>tag(lookup.get(t.k))),k=A.slice(0,2).join();if(seen.has(k))continue;seen.add(k);
  const x=ratio(val(X),d),h=divide(n,square(d)),y=radical(h),fresh=[...new Set(A.filter(t=>!base.includes(t)))];
  sites.push({i,x,y,fresh,sp:fresh.map(j=>known[j].I)});
 }
 const old=base.map(j=>known[j].I),low=sites.filter(p=>p.fresh.length<2),high=sites.filter(p=>p.fresh.length===2),hits=[];
 if(low.length<6)return {low:low.length,high:high.length,hits};
 if(L.lowOnly(old,low))hits.push({onlyLow:true});
 for(const seed of high){const others=low.filter(p=>p.fresh.every(c=>seed.fresh.includes(c)));if(others.length<6)continue;
  const H=[...old,...seed.sp],all=[seed,...others].flatMap(p=>[[p.x,p.y],[p.x,neg(p.y)]]);if(L.bound(H,all,13))hits.push({seed:seed.i,lows:others.map(r=>r.i)});}
 return {low:low.length,high:high.length,hits};
}
function grade(ctx,data,initial,bank=D.realBank(),memo=new Map()){
 if(initial.start!==data.start||initial.end!==data.end)throw Error('foreign projection receipt');
 const result=[],maps=new Map(data.rows.map(r=>[r.k,r]));let maxLow=0;
 for(const z of initial.hits){const row=maps.get(z.k),u=bank.roots(row.u.map(BigInt))[z.i],v=bank.roots(row.v.map(BigInt))[z.j],k=[u.k,u.I,v.k,v.I].join('|');
  if(!memo.has(k))memo.set(k,atShape(ctx,u,v));const q=memo.get(k);maxLow=Math.max(maxLow,q.low);if(q.hits.length)result.push({k:z.k,i:z.i,j:z.j,...q});}
 return {start:data.start,end:data.end,initial:initial.hits.length,maxLow,result};
}
module.exports={atShape,grade};