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
function boxes(v){
  const A=fit(7,3),B=fit(6,1);
  for(const [S,pos,n] of [[B,0,"b"],[A,0,"a0"],[A,1,"a1"],[A,2,"a2"]])if(v[n]){
    for(let j=0;j<S[0].length;j++){
      if(j<=pos)S[0][j]=max(S[0][j],v[n][0]);
      if(j>=pos)S[1][j]=min(S[1][j],v[n][1]);
    }
  }
  return [A,B,...(v.y||[Q(11,8),Q(19,10)]),...(v.t||[zero,one])];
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
function certify(v,code){
  const [A,B,yl,yh,tl,th]=boxes(v),[l,h]=A,[L,H]=B;
  if(l.some((v,i)=>gt(v,h[i]))||L.some((v,i)=>gt(v,H[i])))return true;
  const xu=min(Q(13,4),sum(h)),yu=min(yh,sum(H)),X=max(Q(27,10),add(one,div(one,mul(two,sub(yu,one))))),Y=max(yl,add(one,
  div(one,mul(two,sub(xu,one)))));
  if(lt(xu,X)||lt(yu,Y)||gt(sum(l),xu)||gt(sum(L),yu)||gt(sum(l.slice(3)),th)||lt(sum(h.slice(3)),tl)||lt(add(th,sum(h.slice(0,
  3))),X))return true;
  const w=L[0],d=pos(add(sub(one,yh),w)),sd=[],third=Q(1,3),fourth=Q(1,4);
  for(let m=0;m<8;m++){
    let viable=true,low=zero,hi=th;
    for(let i=0;i<3;i++){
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
    sd.push([mul(low,sq(d)),mul(w,sq(pos(sub(one,hi))))]);
  }
  if(!sd.length)return true;
  const a=code?Q(Math.floor(code/100),10):Q(3,2),b=code?Q(code%100,10):Q(3,2),ca=sub(eight,b),cb=sub(eight,a);
  const pa=sideBox(l,h,X,a,ca),p1=sideBox(l.slice(0,3),h.slice(0,3),sub(X,th),a,ca),p2=sideBox(l.slice(3),h.slice(3),max(tl,
  sub(X,sum(h.slice(0,3)))),a,ca),pb=sideBox(L,H,Y,b,cb);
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
function verify(codes){
  const roots=[["y",55,76,40],["b",5,20,20],["t",0,20,20],["a2",5,15,20],["a1",5,15,20],["a0",5,20,20]],hist={
  },failed=[];
  let nodes=0,empty=0,priced=0,minimum=null;
  function go(v,depth,path){
    if(nodes>=codes.length)throw Error("short forest");
    const code=codes[nodes++];
    if(code!==-1){
      const z=certify(v,code);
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
      const n=["b","a2","y"][depth-6];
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
import {
  readFileSync
}
from "node:fs";
const codes=JSON.parse(readFileSync(new URL("./seven_six_forest.json",import.meta.url),"utf8"));
const r=verify(codes);
if(r.failed.length)throw Error(JSON.stringify(r.failed));
console.log(JSON.stringify(r));
