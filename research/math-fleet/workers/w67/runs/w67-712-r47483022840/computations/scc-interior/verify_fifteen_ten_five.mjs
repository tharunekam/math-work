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
const pos=x=>max(zero,x),lt=(x,y)=>cmp(x,y)<0,gt=(x,y)=>cmp(x,y)>0;
function surplus(price,mass,cost,other){
  const tau=min(one,sub(other,one)),cut=mul(two,tau),v=sub(div(price,two),mul(tau,cost)),K=sub(mul(price,mass),cost);
  const t1=gt(K,zero)?min(cut,div(pos(v),K)):cut, g1=sub(mul(t1,v),div(mul(K,sq(t1)),two));
  const t2=max(cut,div(one,mul(two,mass))),g2=sub(div(mul(price,t2),two),div(mul(mul(price,mass),sq(t2)),two));
  return gt(g2,g1)?[g2,t2]:[g1,t1];
}
function cut(box,i,span){
  const [lo,hi]=box,[x,y]=span;
  return [lo.map((v,j)=>j<=i?max(v,x):v),hi.map((v,j)=>j>=i?min(v,y):v)];
}
function masks(P,w,d,t,k){
  const out=[],third=Q(1,3),fourth=Q(1,4);
  for(let m=0;m<1<<k;m++){
    let lo=zero,hi=t,ok=true;
    for(let i=0;i<k;i++){
      if(m>>i&1){
        lo=add(lo,P[0][i]);
        hi=add(hi,P[1][i]);
      }
      for(let z=0;z<i;z++)if(((m>>i)^(m>>z))&1){
        if(gt(mul(P[0][i],P[0][z]),fourth)&&gt(mul(w,P[0][i]),fourth)&&gt(mul(w,P[0][z]),fourth))ok=false;
      }
    }
    if(!ok)continue;
    lo=max(lo,sub(one,div(third,w)));
    if(gt(d,zero))hi=min(hi,div(third,d));
    if(gt(lo,hi))continue;
    for(let u=Number(40n*lo[0]/lo[1]);u<=Number(40n*hi[0]/hi[1]);u++){
      const a=max(lo,Q(u,40)),b=min(hi,Q(u+1,40));
      if(cmp(a,b)<=0)out.push([a,b]);
    }
  }
  return out;
}
function score(n,m,k,l,xl,xu,yl,yu,code,cell={
},group=false){
  let A=fit(n,k),B=fit(m,l);
  if(cell.w)B=cut(B,0,cell.w);
  if(cell.b1)B=cut(B,1,cell.b1);
  for(let i=0;i<k;i++)if(cell["a"+i])A=cut(A,i,cell["a"+i]);
  if(A[0].some((v,i)=>gt(v,A[1][i]))||B[0].some((v,i)=>gt(v,B[1][i])))return true;
  xu=min(xu,sum(A[1]));
  yu=min(yu,sum(B[1]));
  if(cmp(xu,one)<=0||cmp(yu,one)<=0)return true;
  xl=max(xl,add(one,div(one,mul(two,sub(yu,one)))));
  yl=max(yl,add(one,div(one,mul(two,sub(xu,one)))));
  if(gt(xl,xu)||gt(yl,yu)||gt(sum(A[0]),xu)||gt(sum(B[0]),yu))return true;
  const [tl,tu]=cell.t||[zero,Q(n-k,4)],w=B[0][0],d=pos(add(sub(one,yu),w)),bh=B[1].slice();
  let D=null;
  if(group){
    const [low,high]=A;
    if(cmp(add(tu,sum(high.slice(0,k))),Q(27,10))<=0||gt(xl,add(tu,sum(high.slice(0,k))))||lt(xu,add(tl,sum(low.slice(0,k)))))return true;
    for(let i=0;i<k;i++)low[i]=max(low[i],div(sub(sub(xl,tu),sum(high.slice(0,i))),Q(k-i)));
    if(low.some((v,i)=>gt(v,high[i])))return true;
    D=masks(A,w,d,tu,k);
    if(!D.length)return true;
    const half=Q(1,2),fourth=Q(1,4);
    if(k>=2&&gt(low[1],half)&&gt(mul(w,low[1]),fourth)&&gt(mul(low[0],low[1]),fourth)){
      let g=2;
      while(g<k&&gt(mul(low[0],low[g]),fourth)&&gt(mul(w,low[g]),fourth))g++;
      const gm=max(sum(low.slice(0,g)),sub(sub(xl,tu),sum(high.slice(g,k))));
      if(gt(mul(gm,d),Q(1,3))){
        let own=2;
        while(own<g&&gt(mul(low[own],low[own-1]),fourth))own++;
        for(let t=1;t<own;t++)bh[m-t]=min(bh[m-t],div(sub(one,w),Q(own-t)));
      }
    }
  }
  const a=code?Q(Math.floor(code/100),10):Q(3,2),b=code?Q(code%100,10):Q(3,2),ca=sub(eight,b),cb=sub(eight,a),pb=sideBox(B[0],
  bh,yl,b,cb);
  let pa=sideBox(...A,xl,a,ca);
  if(pa===null||pb===null)return true;
  if(group){
    const p1=sideBox(A[0].slice(0,k),A[1].slice(0,k),sub(xl,tu),a,ca),p2=sideBox(A[0].slice(k),A[1].slice(k),max(tl,sub(xl,
    sum(A[1].slice(0,k)))),a,ca);
    if(p1===null||p2===null)return true;
    pa=min(pa,add(p1,p2));
  }
  const phi=(opp,w)=>{
    let z=div(sq(pos(sub(two,opp))),two);
    if(cmp(mul(two,w),opp)>=0)z=max(z,add(sq(pos(sub(one,w))),sq(pos(add(sub(one,opp),w)))));
    return z;
  };
  const H=sub(sub(div(add(a,b),two),div(sq(a),mul(six,sub(six,b)))),div(sq(b),mul(six,sub(six,a))));
  const base=sub(H,div(add(mul(sub(one,phi(yu,B[0][0])),pa),mul(sub(one,phi(xu,A[0][0])),pb)),two));
  const [gA,lA]=surplus(a,xu,pa,yu),[gB,lB]=surplus(b,yu,pb,xu),h=div(sub(six,b),mul(two,a)),j=div(sub(six,a),mul(two,
  b));
  const z0=add(div(one,mul(Q(4),h)),div(one,mul(Q(4),j))),C=add(div(yu,mul(a,h)),div(xu,mul(b,j))),T=add(mul(a,lA),mul(b,
  lB)),z=max(zero,min(Q(1,2),add(z0,div(mul(T,C),two))));
  const moment=add(mul(T,sub(Q(1,2),z)),div(sq(sub(z,z0)),C)),quad=add(div(a,mul(Q(48*m*m),h)),div(b,mul(Q(48*n*n),j)));
  let ext=zero;
  if(D){
    let best=null;
    const F=(v,x)=>div(sub(one,sq(pos(sub(one,x)))),mul(Q(4),v)),inv=x=>gt(x,zero)?div(one,x):zero,W=B[1][0];
    for(const [u,v] of D){
      const ea=pos(sub(sub(mul(u,d),F(j,v)),mul(div(v,xl),pos(sub(Q(1,3),div(one,mul(Q(4),j))))))),eb=pos(sub(sub(mul(w,pos(sub(one,
      v))),F(h,W)),mul(div(W,yl),pos(sub(Q(1,3),div(one,mul(Q(4),h)))))));
      const bonus=add(mul(mul(b,j),mul(add(inv(v),inv(sub(xu,u))),sq(ea))),mul(mul(a,h),mul(add(inv(W),inv(sub(yu,w))),sq(eb))));
      best=best===null?bonus:min(best,bonus);
    }
    ext=best;
  }
  return sum([base,gA,gB,moment,quad,ext]);
}
function verify(codes,n,m){
  const qty=n+m-9;
  let at=0,empty=0,priced=0,minScore=null,groupLeaves=0,fail=[];
  const push=(r,id)=>{
    if(r===true){
      empty++;
      return;
    }
    if(cmp(r,one)<=0)fail.push([id,show(r)]);
    priced++;
    minScore=minScore===null?r:min(minScore,r);
  };
  function descend(k,l,c,node,depth,guide){
    if(typeof node==="number"){
      groupLeaves++;
      push(score(n,m,k,l,...c.x,...c.y,node,c,true),guide);
      return;
    }
    const key=["t","a0","a1","a2","b1","y","w"][depth];
    if(!key||!Array.isArray(node))throw Error("group shape");
    if(key[0]==="a"&&Number(key.slice(1))>=k){
      if(node.length!==1)throw Error("incorrect skip");
      descend(k,l,c,node[0],depth+1,guide);
      return;
    }
    let lo=zero,hi=one,den=10;
    if(key==="t"){
      hi=Q(n-k,4);
      den=20;
    }
    else if(key==="b1"){
      lo=l>=2?Q(1,4):zero;
      hi=l>=2?Q(3,4):Q(1,4);
      den=20;
    }
    else if(key[0]==="a"){
      lo=Q(1,4);
      hi=Number(key.slice(1))?Q(3,4):one;
    }
    else{
      [lo,hi]=c[key];
      den=40;
    }
    let j=0;
    for(let u=Number(BigInt(den)*lo[0]/lo[1]);lt(Q(u,den),hi);u++){
      descend(k,l,{
        ...c,[key]:[max(lo,Q(u,den)),min(hi,Q(u+1,den))]
      },node[j++],depth+1,[...guide,u]);
    }
    if(j!==node.length)throw Error("group coverage");
  }
  for(let k=0;k<=qty;k++)for(let l=0;l<=qty-k;l++){
    const node=codes[at++],xu=sum(fit(n,k)[1]),yu=min(m<=5?Q(8,3):Q(8),sum(fit(m,l)[1]));
    if(typeof node==="number"){
      push(score(n,m,k,l,Q(27,10),xu,one,yu,node),[k,l]);
      continue;
    }
    let e=0;
    for(let i=27;lt(Q(i,10),xu);i++)for(let h=10;lt(Q(h,10),yu);h++){
      const x=[Q(i,10),min(xu,Q(i+1,10))],y=[Q(h,10),min(yu,Q(h+1,10))],z=node[e++];
      if(typeof z==="number"){
        push(score(n,m,k,l,...x,...y,z),[k,l,i,h]);
        continue;
      }
      let t=0;
      for(let w=l?5:0;w<(l?20:5);w++){
        const cell={
          x,y,w:[Q(w,20),Q(w+1,20)]
        },entry=z[t++];
        if(typeof entry==="number"){
          push(score(n,m,k,l,...x,...y,entry,cell),[k,l,i,h,w]);
        }
        else descend(k,l,cell,entry.group,0,[k,l,i,h,w]);
      }
      if(t!==z.length)throw Error("atom coverage");
    }
    if(e!==node.length)throw Error("mass coverage");
  }
  if(at!==codes.length)throw Error("quartile coverage");
  return {
    empty,priced,groupLeaves,minimum:show(minScore),fail
  };
}
import {
  readFileSync
}
from "node:fs";
const forest=JSON.parse(readFileSync(new URL("./fifteen_ten_five_forest.json",import.meta.url),"utf8"));
const receipt=verify(forest,10,5);
if(receipt.fail.length)throw Error(JSON.stringify(receipt.fail));
console.log(JSON.stringify(receipt));
