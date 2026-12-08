'use strict';
const P=require('./projection.js'),A=require('./one-old-axial.js'),I=require('./interval.js'),St=require('./sturm.js'),G=require('./grade.js'),{parse}=require('./group-palettes.js'),{clique}=require('./clique.js');
const {sub,add,mul,scale,sq,C,chi,T,at,am,ac}=P;
function chartRoot(chart,ai,hi,oi,bi,f,root){
 const F=parse(f),D=P.data(chart),S=P.seed(D.old,D.axes[ai],hi,oi),b=A.branches(S)[bi],eq=G.eqTester(F,root);
 let l=BigInt(root.l),h=BigInt(root.h),den=1n<<72n;
 function signAt(p){
   if(eq(p))return 0;
   let lo=l,hi=h,d=den,seq=St.sturm(F),ss=p.length>1?St.sturm(p):null;
   for(let iter=0;iter<512;iter++){
     const low=St.sign(p,lo,d),high=St.sign(p,hi,d);
     if(low===high&&low!==0&&(!ss||St.variation(ss,lo,d)===St.variation(ss,hi,d)))return low;
     const mid=lo+hi;lo*=2n;hi*=2n;d*=2n;
     if(St.variation(seq,lo,d)>St.variation(seq,mid,d))hi=mid;else lo=mid;
   }
   throw Error('failed real sign separation');
 }
 const delta=sub(sq(S.V),scale(mul(S.U,S.W),4));
 const sd=signAt(delta);
 if(sd<0)return [];
 const roots=b.quadratic?(sd?[1,-1]:[0]):[0],out=[];
 for(const dir of roots){
   function equal(E){
     if(!b.quadratic)return eq(add(mul(E[0],b.d),mul(E[1],b.n)));
     const [a,y]=E;
     if(eq(y))return eq(a);
     if(!eq(P.norm(E,S)))return false;
     if(sd===0)return true;
     return signAt(sub(scale(mul(S.U,a),2),mul(S.V,y)))===-dir*signAt(y);
   }
   const vals=S.values;
   if(equal([sub(S.R,C(2)),S.H])||vals.some(z=>equal(z))||vals.some((v,j)=>vals.slice(0,j).some(w=>equal(am(v,w))))){out.push({dir,invalid:true});continue}
   const t=I.interval(Number(l)/Number(den),Number(h)/Number(den));
   const pi=q=>I.polynomial(q,t);
   const ds=pi(delta);
   const sqr=I.interval(Math.sqrt(Math.max(0,ds[0])),Math.sqrt(Math.max(0,ds[1])));
   const s=b.quadratic?I.over(I.plus(I.times(I.point(-1),pi(S.V)),I.times(I.point(dir),sqr)),I.times(I.point(2),pi(S.U))):I.over(pi(b.n),pi(b.d));
   const labels=vals.map(([a,y])=>I.plus(pi(a),I.times(pi(y),s)));
   const mat=I.matrices(D.p.map(q=>q.map(pi)),0,1,2),sites=[];
   for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){
     const L=[i,j,k].map(q=>labels[q]);
     if(!I.zero(I.radial(t,I.dot(mat[0],L),I.dot(mat[1],L),I.dot(mat[2],L))))continue;
     if([3,4,5].some(q=>{const x=I.dot(mat[q+3],L);return !labels.some(v=>I.overlap(v,x))}))continue;
     const c=P.coordinates(chart,...[i,j,k].map(q=>vals[q]));
     if(!equal(P.reduce(P.radial(c),S)))continue;
     if(P.predicted(c,D.p.slice(3)).some(z=>!vals.some(v=>equal(am(z,at(v,c.M))))))continue;
     sites.push(c);
   }
   let bound=sites.length;
   if(bound>=11){
     const points=sites.map((_,i)=>i);
     function qsq([a,y]){return [sq(a),scale(mul(a,y),2),sq(y)]}
     function compatible(p,q){
       const x=am(p.X,q.X),y=am(p.Y,q.Y);
       const u=qsq(x),v=qsq(am(at(y,C(2)),at(x,T)));
       const edge=P.reduce(u.map((z,i)=>add(mul(chi,z),v[i])),S);
       // Reduction multiplies the represented quadratic by U.
       const unit=scale(mul(mul(chi,sq(p.M)),S.U),4);
       return vals.some(v=>equal(am(edge,at(v,unit))));
     }
     const edge=sites.map((p,i)=>sites.map((q,j)=>i===j?false:i>j?compatible(p,q):false));
     for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++)edge[j][i]=edge[i][j];
     bound=clique(points,edge);
   }
   out.push({dir,candidates:sites.length,bound});
 }
 return out;
}
module.exports={chartRoot};
