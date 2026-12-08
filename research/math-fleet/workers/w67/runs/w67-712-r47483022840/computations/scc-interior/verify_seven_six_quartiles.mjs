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
export function replay(){
  const coarse=[];
  for(const [ka,kb,an,ad,bn,bd,cn,cd,i,j] of [[-1,-1,13,4,1,1,2,1,16,15],[-1,-1,27,10,19,10,2,1,17,15],[-1,-1,27,10,11,
  9,11,8,17,15],[2,0,27,10,1,1,2,1,9,16],[2,2,27,10,1,1,2,1,12,16],[3,0,27,10,1,1,2,1,13,14],[4,0,27,10,1,1,2,1,12,14]]){
    const A=fit(7,ka),B=fit(6,kb);
    const r=bound(A,B,max(Q(an,ad),floorMass(B[1])),max(Q(bn,bd),floorMass(A[1])),Q(cn,cd),Q(i,10),Q(j,10));
    if(!r.valid)throw Error("coarse");
    coarse.push(r);
  }
  const prices=[[15,15],[16,14],[17,14],[18,14],[15,14],[14,15],[17,15],[18,13],[17,13],[16,15],[15,12],[19,14],[18,15],
  [16,13]],counts={
  };
  let weakest=null,faces=0;
  for(let j=55;j<76;j++)for(let k=5;k<20;k++){
    const A=fit(7,2),B=fit(6,1),ylo=Q(j,40),yhi=Q(j+1,40);
    B[0][0]=Q(k,20);
    B[1][0]=Q(k+1,20);
    const X=max(Q(27,10),floorMass([min(yhi,sum(B[1]))])),Y=max(ylo,floorMass([min(Q(13,4),sum(A[1]))]));
    let ok=false;
    for(const [i,h] of prices){
      const r=bound(A,B,X,Y,yhi,Q(i,10),Q(h,10));
      if(r.empty){
        counts.empty=(counts.empty||0)+1;
        ok=true;
        break;
      }
      if(!r.valid)continue;
      const score=Q(...r.score.split("/"));
      weakest=weakest===null?score:min(weakest,score);
      const key=i+","+h;
      counts[key]=(counts[key]||0)+1;
      ok=true;
      break;
    }
    if(!ok)throw Error("unresolved "+j+","+k);
    faces++;
  }
  return {
    coarse,faces,counts,weakest:show(weakest)
  };
}
if(import.meta.url===new URL("file:"+process.argv[1]).href)console.log(JSON.stringify(replay()));
