'use strict';
const I=require('../triangle-calibration/integer-interval.js'),P=require('../five-chord/projection.js'),St=require('../five-chord/sturm.js'),G=require('../five-chord/grade.js'),{clique}=require('../five-chord/clique.js'),H=require('./bisector-system.js');
const {sub}=P,Q=1n<<72n;
function realRoots(f){
 const max=f.slice(0,-1).reduce((r,x)=>{x=x<0n?-x:x;return r>x?r:x},0n),bound=2n+max/(f.at(-1)<0n?-f.at(-1):f.at(-1));
 const s=St.sturm(f),rr=[];function visit(l,h,vl,vh){
  if(vl===vh)return;if(h-l<=1n){if(vl-vh!==1)throw Error('increase root precision');rr.push({l:String(l),h:String(h),count:1});return}
  const m=(l+h)>>1n,vm=St.variation(s,m,Q);visit(l,m,vl,vm);visit(m,h,vm,vh);
 }
 visit(-bound*Q,bound*Q,St.variation(s,-bound*Q,Q),St.variation(s,bound*Q,Q));return rr;
}
const add=I.plus,minus=I.minus,times=I.times,over=I.over,two=I.point(2),one=I.point(1),four=I.point(4);
function candidates(a,b,c,L){
 const D=minus(four,times(a,a)),g=minus(times(two,b),times(a,c)),h=minus(times(two,c),times(a,b)),sites=[];
 for(let i=0;i<L.length;i++)for(let j=0;j<L.length;j++){
  const B=over(add(L[i],L[j]),two),X=over(minus(L[j],L[i]),two);
  for(let k=0;k<L.length;k++){const Y=minus(B,L[k]);
   if(!I.zero(minus(times(D,minus(B,one)),minus(add(times(X,X),times(Y,Y)),times(a,times(X,Y))))))continue;
   const Z=over(add(times(g,X),times(h,Y)),D);
   if([add(B,Y),minus(B,Z),add(B,Z)].every(s=>L.some(p=>I.overlap(p,s))))sites.push({X,Y});
  }
 }return sites;
}
function edge(a,p,q){
 const x=minus(p.X,q.X),y=minus(p.Y,q.Y);
 return over(minus(add(times(x,x),times(y,y)),times(a,times(x,y))),minus(four,times(a,a)));
}
function cutoff(a,sites,L){
 if(sites.length<=10)return sites.length;
 const E=sites.map((p,i)=>sites.map((q,j)=>j<i?L.some(x=>I.overlap(x,edge(a,p,q))):false));
 for(let i=0;i<E.length;i++)for(let j=0;j<i;j++)E[j][i]=E[i][j];
 return clique(sites.map((_,i)=>i),E);
}
function seven(a,b,c,L){
 const pool=candidates(a,b,c,L);let best=0;
 if(pool.length<=10)best=pool.length;
 else{const es=[];for(let i=0;i<pool.length;i++)for(let j=0;j<i;j++)es.push(edge(a,pool[i],pool[j]));for(const e of [...es,one])best=Math.max(best,cutoff(a,pool,[...L,e]))}
 const extras=[one];for(let i=0;i<7;i++)for(let j=0;j<=i;j++){const sum=add(L[i],L[j]);extras.push(over(sum,two));for(const v of L)extras.push(minus(sum,v))}
 for(const e of extras){if(e[1]<=0n)continue;const ks=[...L,e];best=Math.max(best,cutoff(a,candidates(a,b,c,ks),ks));}
 return best;
}
function gradeSeed(row,r){
 const eq=G.eqTester(row.F,r),iv=I.fromRoot(r.l,r.h,Q),evalP=f=>I.polynomial(f,iv),den=evalP(row.d),abc=row.z.map(p=>over(evalP(p),den));
 if(abc.some(v=>v[0]>=two[1]||v[1]<=-two[1]))return null;
 if(abc.some(v=>v[1]>=two[1]||v[0]<=-two[1]))throw Error('refine boundary');
 const vals=H.old.map(f=>H.affine(f,row.z,row.d)),extra=H.affine(H.spoke[row.missing],row.z,row.d);
 if(!vals.some(n=>eq(sub(n,extra))))vals.push(extra);
 const V=vals.map(x=>over(evalP(x),den));
 return {colors:V.length,upper:V.length===8?cutoff(abc[0],candidates(...abc,V),V):seven(...abc,V)};
}
module.exports={realRoots,candidates,edge,cutoff,seven,gradeSeed};
