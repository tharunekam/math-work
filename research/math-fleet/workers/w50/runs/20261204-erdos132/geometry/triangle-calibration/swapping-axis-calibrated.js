'use strict';
const H=require('./three-old-subsets.js'),A=require('./swapping-axis-support.js'),P=require('../five-chord/projection.js'),I=require('./integer-interval.js'),St=require('../five-chord/sturm.js'),G=require('../five-chord/grade.js'),{parse}=require('../five-chord/group-palettes.js');
const {C,add,sub,mul,scale,sq}=P;
function prepare(r) {
 const f=parse(r.f),eq=G.eqTester(f,r),den=1n<<72n,tt=I.fromRoot(r.l,r.h,den),pi=a=>I.polynomial(a,tt),d=pi(H.D);
 const aa=A.proj.map(pi),old=H.old.map(pi),two=I.point(2);
 function sign(p){if(eq(p))return 0;const x=pi(p);if(x[0]>0n)return 1;if(x[1]<0n)return -1;
   let lo=BigInt(r.l),hi=BigInt(r.h),de=den;const seq=St.sturm(f),ss=p.length>1?St.sturm(p):null;
   for(let n=0;n<256;n++){
    const vi=St.sign(p,lo,de),vj=St.sign(p,hi,de);if(vi&&vi===vj&&(!ss||St.variation(ss,lo,de)===St.variation(ss,hi,de)))return vi;
    const mid=lo+hi;lo*=2n;hi*=2n;de*=2n;if(St.variation(seq,lo,de)>St.variation(seq,mid,de))hi=mid;else lo=mid;
   }
   throw Error('sign isolation');
 }
 function rootZero(v,off,coef){
  if(v.poly)return eq(add(off,mul(coef,v.poly)));
  if(eq(coef))return eq(off);
  const s=v.curve;if(!eq(P.norm([off,coef],s)))return false;
  if(v.dir===0)return true;
  return sign(sub(scale(off,2),mul(s.V,coef)))===-v.dir*sign(coef);
 }
 function equalRadius(a,b){
  if(!I.overlap(a.iv,b.iv))return false;
  if(a.poly)return rootZero(b,scale(a.poly,-1),C(1));
  if(b.poly)return rootZero(a,scale(b.poly,-1),C(1));
  const t=a.curve,s=b.curve,off=sub(t.W,s.W),coef=sub(t.V,s.V);
  if(eq(coef)&&eq(off))return a.dir===b.dir;
  return rootZero(a,off,coef)&&rootZero(b,off,coef);
 }
 const radii=A.rr.map(v=>({poly:v,iv:pi(v)}));
 for(const z of A.curves()){
  const dis=sub(sq(z.V),scale(z.W,4)),sig=sign(dis);if(sig<0)continue;
  const s=I.sqrt(pi(dis));
  for(const dir of (sig?[-1,1]:[0])){
    const v={curve:z,dir,iv:I.over(I.plus(I.times(I.point(-1),pi(z.V)),I.times(I.point(dir),s)),two)};
    if(rootZero(v,[],C(1))||rootZero(v,sub(scale(z.W,-1),H.D),scale(z.V,-1)))continue;
    if(!radii.some(q=>equalRadius(v,q)))radii.push(v);
  }
 }
 const ranks=[];for(const [rad,v] of radii.entries())for(let axis=0;axis<3;axis++)ranks.push({rad,axis,iv:v.iv});
 ranks.push({rad:-1,axis:0,iv:I.point(0)});
 const Sp=ranks.map(z=>aa.map(a=>I.plus(d,I.minus(I.times(z.iv,z.iv),I.times(a,z.iv)))));
 function between(a,b){
   if(a.axis===b.axis){const q=I.minus(a.iv,b.iv);return I.times(q,q)}
   return I.plus(I.plus(I.times(a.iv,a.iv),I.times(b.iv,b.iv)),I.times(a.iv,b.iv));
 }
 const pairs=ranks.map((v,i)=>ranks.slice(0,i).map(u=>between(v,u)));
 return {tt,d,aa,old,radii,ranks,Sp,pairs};
}
function coloring(z){
 const joined=[...z.old,...z.Sp.flat(),...z.pairs.flat()],index=joined.map((v,i)=>[v,i]).sort((a,b)=>a[0][0]<b[0][0]?-1:a[0][0]>b[0][0]?1:0);
 const vals=Array(joined.length);let color=-1,high=null;
 for(const [[lo,hi],slot] of index){if(high===null||lo>high){color++;high=hi}else if(hi>high)high=hi;vals[slot]=color;}
 const hull=Array(color+1).fill(null);for(const [v,n] of index){const j=vals[n],h=hull[j];if(!h)hull[j]=[...v];else{if(v[0]<h[0])h[0]=v[0];if(v[1]>h[1])h[1]=v[1]}}
 let k=0;const old=z.old.map(()=>vals[k++]),Sp=z.Sp.map(z=>z.map(()=>vals[k++])),pairs=z.pairs.map(z=>z.map(()=>vals[k++]));
 return {old,Sp,pairs,colors:color+1,hull};
}
function five(z){
 const t=coloring(z),base=new Set(t.old),candidates=z.ranks.map((_,i)=>i).filter(i=>new Set([...base,...t.Sp[i]]).size<=6),sets=[];
 let best=0;
 function search(picked,from,labels){
   best=Math.max(best,picked.length);if(picked.length===5){sets.push({picked,colors:[...labels].sort((a,b)=>a-b)});return}
   for(let j=from;j<candidates.length;j++){
     const v=candidates[j],col=new Set(labels);
     for(const y of t.Sp[v])col.add(y);if(col.size>8)continue;
     for(const p of picked)col.add(t.pairs[v][p]);if(col.size>8)continue;
     search([...picked,v],j+1,col);
   }
 }
 search([],0,base);return {best,count:sets.length,sets};
}
module.exports={prepare,coloring,five};
