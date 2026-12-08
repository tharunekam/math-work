'use strict';
const P=require('../five-chord/projection.js'),I=require('../triangle-calibration/integer-interval.js'),Grade=require('../five-chord/grade.js'),St=require('../five-chord/sturm.js'),H=require('./bisector-system.js'),K=require('./bisector-drop.js'),G=require('./antipodal-grade.js');
const {C,sub,scale}=P,Q=1n<<72n;
function sign(p,f,r,eq){
 if(eq(p))return 0;let l=BigInt(r.l),h=BigInt(r.h),d=Q;
 const seq=St.sturm(f),ss=p.length>1?St.sturm(p):null;
 while(true){const a=St.sign(p,l,d),b=St.sign(p,h,d);if(a&&a===b&&(!ss||St.variation(ss,l,d)===St.variation(ss,h,d)))return a;
 const m=l+h;l*=2n;h*=2n;d*=2n;if(St.variation(seq,l,d)>St.variation(seq,m,d))h=m;else l=m;}
}
function grade(row){
 const F=K.field(row.f),{c,minus,times,padd}=F,neg=p=>p.map(q=>minus(c(0),q)),psub=(p,q)=>padd(p,neg(q));
 const combine=co=>co.slice(1).reduce((p,q,i)=>padd(p,row.abc[i].map(r=>times(F.eval2(q),r))),[times(F.eval2(co[0]),row.d)]);
 const old=H.old.map(combine),sp=H.spoke.map(combine),bad=[...old,...sp,psub(combine(H.B),[times(times(c(2),F.eval2(C(1))),row.d)])];
 for(let i=0;i<7;i++)for(let j=0;j<i;j++)bad.push(psub(old[i],old[j]));
 for(let i=0;i<4;i++)for(let j=0;j<i;j++)bad.push(psub(sp[i],sp[j]));
 if(bad.some(q=>!q.length||q.every(F.zero)))return [];
 if(!row.poly.length)throw Error('uncut ruled family');
 const rr=G.realRoots(row.f),yr=G.realRoots(row.poly),out=[];
 for(const [j,z]of rr.entries())for(const q of yr){
  const eq0=Grade.eqTester(row.poly,q),toPoly=(p,i)=>P.add(p.map(a=>a[i]),[]);
  function eq(p){const a=toPoly(p,0),b=toPoly(p,1);if(eq0(b)||row.f.length===2)return eq0(a);
    if(!eq0(F.norm(p)))return false;
    return sign(sub(scale(a,2),scale(b,row.f[1])),row.poly,q,eq0)===(j===0?1:-1)*sign(b,row.poly,q,eq0);
  }
  if(!eq(row.gp)||bad.some(eq))continue;
  const iv=I.fromRoot(q.l,q.h,Q),u=I.times(I.point(F.L),I.fromRoot(z.l,z.h,Q));
  const evalP=p=>I.plus(I.polynomial(toPoly(p,0),iv),I.times(u,I.polynomial(toPoly(p,1),iv)));
  const den=evalP([row.d]),abc=row.abc.map(x=>I.over(evalP(x),den));
  if(abc.some(z=>z[0]>=2n*I.S||z[1]<=-2n*I.S))continue;if(abc.some(z=>z[1]>=2n*I.S||z[0]<=-2n*I.S))throw Error('angular boundary');
  const vals=[...old];if(!old.some(p=>eq(psub(p,sp[row.missing]))))vals.push(sp[row.missing]);
  const lc=evalP([times(F.eval2(C(1)),row.d)]),L=vals.map(v=>I.over(evalP(v),lc));
  const cap=L.length===8?G.cutoff(abc[0],G.candidates(...abc,L),L):G.seven(...abc,L);
  out.push({lambda:z.l,free:q.l,k:L.length,cap});
 }return out;
}
module.exports={grade};
