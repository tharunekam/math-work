const Q=(n,d=1n)=>{
  n=BigInt(n);
  d=BigInt(d);
  if(d<=0n)throw Error("denominator");
  let a=n<0n?-n:n,b=d;
  while(b){
    const c=a%b;
    a=b;
    b=c;
  }
  return[n/a,d/a];
};
const add=(x,y)=>Q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]),sub=(x,y)=>Q(x[0]*y[1]-x[1]*y[0],x[1]*y[1]),mul=(x,y)=>Q(x[0]*y[0],
x[1]*y[1]),div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]),cmp=(x,y)=>x[0]*y[1]<x[1]*y[0]?-1:x[0]*y[1]>x[1]*y[0]?1:0,sq=x=>mul(x,x),
max=(a,b)=>cmp(a,b)>=0?a:b,show=x=>x[0]+"/"+x[1];
const one=Q(1),two=Q(2),six=Q(6),eight=Q(8);
const zero=Q(0), min=(x,y)=>cmp(x,y)<=0?x:y, sum=xs=>xs.reduce(add,zero),clamp=(x,lo,hi)=>max(lo,min(x,hi));
function sideBox(lo,hi,X,a,c){
  const cut=div(a,c),peak=div(cut,two),n=lo.length;
  let best=null;
  for(let k=0;k<=n;k++){
    if(hi.slice(0,k).some(v=>cmp(v,cut)<0))continue;
    const lows=lo.slice(k),highs=hi.slice(k).map(v=>min(v,cut));
    if(lows.some((v,i)=>cmp(v,highs[i])>0))continue;
    const need=sub(X,sum(hi.slice(0,k)));
    if(cmp(sum(highs),need)<0)continue;
    const ats=t=>sum(lows.map((v,i)=>clamp(t,v,highs[i])));
    let level=peak;
    if(cmp(ats(level),need)<0){
      const ends=[...lows,...highs].filter(x=>cmp(x,level)>0).sort(cmp);
      for(const z of ends){
        const v=ats(level),w=ats(z);
        if(cmp(w,need)>=0){
          level=add(level,div(mul(sub(need,v),sub(z,level)),sub(w,v)));
          break;
        }
        level=z;
      }
    }
    if(cmp(ats(level),need)<0)throw Error("water filling");
    const p=lows.map((v,i)=>clamp(level,v,highs[i]));
    const cost=sum(p.map(x=>mul(x,sub(a,mul(c,x)))));
    best=best===null?cost:max(best,cost);
  }
  return best;
}
function fit(n,k){
  const lo=Array.from({
    length:n
  },(_,i)=>i<k?Q(1,4):zero),hi=Array.from({
    length:n
  },(_,i)=>k>=0&&i>=k?Q(1,4):i?Q(3,4):one);
  return [lo,hi];
}
const pos=x=>max(zero,x),ne=x=>Q(-x[0],x[1]), lt=(x,y)=>cmp(x,y)<0,gt=(x,y)=>cmp(x,y)>0;
function boxes(k,v){
  const A=fit(8,k),B=fit(5,1);
  for(const [S,pos,n] of [[B,0,"b"],[A,0,"a0"],[A,1,"a1"],[A,2,"a2"]])if(v[n]){
    for(let j=0;j<S[0].length;j++){
      if(j<=pos)S[0][j]=max(S[0][j],v[n][0]);
      if(j>=pos)S[1][j]=min(S[1][j],v[n][1]);
    }
  }
  return [A,B,...(v.y||[Q(9,8),two]),...(v.t||[zero,Q(8-k,4)])];
}
function reserve(D,K,e){
  if(D[0]===0n)return zero;
  const N=Number((100n*K[0]-1n)/K[1]);
  let lo=0,hi=N;
  const t=Q(1,100);
  while(lo<hi){
    const j=Math.floor((lo+hi)/2),m=Q(j,100);
    // The forward difference is nonnegative exactly when this product exceeds e squared.
    const lhs=mul(Q(12),mul(D,mul(sub(K,m),sub(sub(K,m),t))));
    if(cmp(lhs,sq(e))>=0)lo=j+1;
    else hi=j;
  }
  const m=Q(lo,100);
  return mul(m,sub(D,div(sq(e),mul(Q(12),mul(K,sub(K,m))))));
}
function certify(top,v,code){
  const [A,B,yl,yh,tl,th]=boxes(top,v),[l,h]=A,[L,H]=B;
  if(l.some((v,i)=>gt(v,h[i]))||L.some((v,i)=>gt(v,H[i])))return true;
  const xu=min(Q(4),sum(h)),yu=min(yh,sum(H)),X=max(Q(27,10),add(one,div(one,mul(two,sub(yu,one))))),Y=max(yl,add(one,
  div(one,mul(two,sub(xu,one)))));
  if(lt(xu,X)||lt(yu,Y)||gt(sum(l),xu)||gt(sum(L),yu)||gt(sum(l.slice(top)),th)||lt(sum(h.slice(top)),tl)||lt(add(th,sum(h.slice(0,
  top))),X))return true;
  const w=L[0],d=pos(add(sub(one,yh),w)),sd=[],third=Q(1,3),fourth=Q(1,4);
  for(let m=0;m<(1<<top);m++){
    let viable=true,low=zero,hi=th;
    for(let i=0;i<top;i++){
      if(m>>i&1){
        low=add(low,l[i]);
        hi=add(hi,h[i]);
      }
      for(let j=0;j<i;j++)if(((m>>i)^(m>>j))&1){
        if(gt(mul(l[i],l[j]),fourth)&&gt(mul(l[i],w),fourth)&&gt(mul(l[j],w),fourth))viable=false;
      }
    }
    if(!viable)continue;
    low=max(low,sub(one,div(third,w)));
    if(d[0]>0n)hi=min(hi,div(third,d));
    if(gt(low,hi))continue;
    for(let z=Number((40n*low[0])/low[1]);z<=Number((40n*hi[0])/hi[1]);z++){
      const l=max(low,Q(z,40)),h=min(hi,Q(z+1,40));
      if(cmp(l,h)<=0)sd.push([mul(l,sq(d)),mul(w,sq(pos(sub(one,h))))]);
    }
  }
  if(!sd.length)return true;
  let nh=0;
  if(gt(l[1],Q(1,2))&&gt(mul(w,l[1]),fourth)&&gt(mul(l[0],l[1]),fourth)&&gt(mul(add(l[0],l[1]),d),third)){
    nh=2;
    while(nh<top&&gt(mul(l[nh],l[nh-1]),fourth)&&gt(mul(l[nh],w),fourth))nh++;
  }
  const hh=H.slice();
  if(nh>=2)hh[hh.length-1]=min(hh.at(-1),div(sub(one,w),Q(nh-1)));
  const a=code?Q(Math.floor(code/100),10):Q(3,2),b=code?Q(code%100,10):Q(3,2),ca=sub(eight,b),cb=sub(eight,a);
  const pa=sideBox(l,h,X,a,ca),p1=sideBox(l.slice(0,top),h.slice(0,top),sub(X,th),a,ca),p2=sideBox(l.slice(top),h.slice(top),
  max(tl,sub(X,sum(h.slice(0,top)))),a,ca),pb=sideBox(L,hh,Y,b,cb);
  if([pa,p1,p2,pb].includes(null))return true;
  let phi=div(sq(pos(sub(two,yh))),two);
  if(cmp(mul(two,w),yh)>=0)phi=max(phi,add(sq(pos(sub(one,w))),sq(pos(add(sub(one,yh),w)))));
  const J=sub(sub(div(add(a,b),two),div(sq(a),mul(six,sub(six,b)))),div(sq(b),mul(six,sub(six,a)))),base=sub(J,div(add(mul(sub(one,
  phi),min(pa,add(p1,p2))),pb),two));
  const KA=div(sub(six,a),two),KB=div(sub(six,b),two);
  let lowest=null;
  for(const [da,db] of sd){
    const z=add(base,add(reserve(da,KA,b),reserve(db,KB,a)));
    lowest=lowest===null?z:min(lowest,z);
  }
  return lowest;
}
function verify(top,codes){
  const roots=[["y",22,40,20],["b",5,20,20],["t",0,5*(8-top),20],...Array.from({
    length:top
  },(_,j)=>["a"+(top-1-j),5,top-1-j?15:20,20])],hist={
  },failed=[];
  let nodes=0,empty=0,priced=0,minimum=null;
  function go(v,depth,path){
    if(nodes>=codes.length)throw Error("short forest");
    const code=codes[nodes++];
    if(code!==-1){
      const z=certify(top,v,code);
      if(z===true){
        empty++;
        return;
      }
      if(cmp(z,one)<=0){
        failed.push([path,code,show(z)]);
        return;
      }
      priced++;
      minimum=minimum===null?z:min(minimum,z);
      return;
    }
    if(depth<roots.length){
      const [n,lo,hi,dx]=roots[depth];
      for(let j=lo;j<hi;j++)go({
        ...v,[n]:[Q(j,dx),Q(j+1,dx)]
      },depth+1,[...path,j]);
    }
    else{
      const n=["b","y","a2"][depth-roots.length];
      if(!n)throw Error("unsupported tree depth");
      const [u,w]=v[n],s=div(sub(w,u),Q(5));
      for(let j=0;j<5;j++)go({
        ...v,[n]:[add(u,mul(s,Q(j))),add(u,mul(s,Q(j+1)))]
      },depth+1,[...path,j]);
    }
  }
  go({
  },0,[]);
  if(nodes!==codes.length)throw Error("trailing nodes");
  return {
    nodes,empty,priced,minimum:show(minimum),failed
  };
}
function bound(A,B,amin,bmin,bmax,a,b){
  const pa=sideBox(...A,amin,a,sub(eight,b)),pb=sideBox(...B,bmin,b,sub(eight,a));
  if(pa===null||pb===null)return {
    empty:true
  };
  const H=sub(sub(div(add(a,b),two),div(sq(a),mul(six,sub(six,b)))),div(sq(b),mul(six,sub(six,a))));
  let phi=div(sq(max(zero,sub(two,bmax))),two);
  if(cmp(mul(two,B[0][0]),bmax)>=0)phi=max(phi,add(sq(max(zero,sub(one,B[0][0]))),sq(max(zero,add(sub(one,bmax),B[0][0])))));
  const factor=sub(one,phi),score=sub(H,div(add(mul(factor,pa),pb),two));
  return{
    price:[show(a),show(b)],penalties:[show(pa),show(pb)],factor:show(factor),score:show(score),valid:cmp(score,one)>0
  };
}
function floorMass(hi){
  return add(one,div(one,mul(two,sub(sum(hi),one))));
}
function coarseEight(){
  const out=[];
  for(const [k,l,i,j] of [[1,0,9,20],[1,1,9,20],[1,2,8,18],[1,3,7,18],[2,0,4,19],[2,2,10,18],[3,0,6,18],[4,0,6,18]]){
    const A=fit(8,k),B=fit(5,l),xcap=sum(A[1]),ycap=min(Q(8,3),sum(B[1])),x=max(Q(27,10),floorMass([ycap])),y=floorMass([xcap]);
    if(lt0(xcap,x)||lt0(ycap,y)){
      out.push([k,l,"empty"]);
      continue;
    }
    const r=bound(A,B,x,y,ycap,Q(i,10),Q(j,10));
    if(!r.valid)throw Error("coarse "+k+","+l);
    out.push([k,l,r]);
  }
  return out;
}
function lt0(x,y){
  return cmp(x,y)<0;
}
import {
  readFileSync
}
from "node:fs";
const [twoForest,threeForest]=JSON.parse(readFileSync(new URL("./eight_five_forest.json",import.meta.url),"utf8"));
const receipt={
  coarse:coarseEight(),two:verify(2,twoForest),three:verify(3,threeForest)
};
if(receipt.two.failed.length||receipt.three.failed.length)throw Error("unresolved leaves");
console.log(JSON.stringify(receipt));
