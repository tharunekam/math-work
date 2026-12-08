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
  return max(zero,max(g1,g2));
}
function score(n,m,k,l,yl,yu,code){
  const A=fit(n,k),B=fit(m,l),xu=sum(A[1]);
  yu=min(yu,sum(B[1]));
  if(cmp(xu,one)<=0||cmp(yu,one)<=0)return true;
  const xl=max(Q(27,10),add(one,div(one,mul(two,sub(yu,one)))));
  yl=max(yl,add(one,div(one,mul(two,sub(xu,one)))));
  if(gt(xl,xu)||gt(yl,yu)||gt(sum(A[0]),xu)||gt(sum(B[0]),yu))return true;
  const a=code?Q(Math.floor(code/100),10):Q(3,2),b=code?Q(code%100,10):Q(3,2),ca=sub(eight,b),cb=sub(eight,a),pa=sideBox(...A,
  xl,a,ca),pb=sideBox(...B,yl,b,cb);
  if(pa===null||pb===null)return true;
  const phi=(opp,w)=>{
    let z=div(sq(pos(sub(two,opp))),two);
    if(cmp(mul(two,w),opp)>=0)z=max(z,add(sq(pos(sub(one,w))),sq(pos(add(sub(one,opp),w)))));
    return z;
  };
  const H=sub(sub(div(add(a,b),two),div(sq(a),mul(six,sub(six,b)))),div(sq(b),mul(six,sub(six,a))));
  const base=sub(H,div(add(mul(sub(one,phi(yu,B[0][0])),pa),mul(sub(one,phi(xu,A[0][0])),pb)),two));
  return add(base,add(surplus(a,xu,pa,yu),surplus(b,yu,pb,xu)));
}
const certificates=[[6,7,[0,0,0,0,0,0,0,0,0,1519,1519,1220,1516,1715,1517]],[7,6,[0,0,0,0,0,0,0,0,0,1220,1220,1220,1318,
[1519,1518,1714,1519],1519]],[8,5,[0,0,0,0,0,0,1220,1220,1220,1220,1220,1220,1220,[1220,1220,1519],1220]],[6,8,[0,0,0,
0,0,0,0,0,0,0,0,1517,1518,1519,1519,1813,2113,1715,1614,1715,1616]]];
export function replay(){
  const output=[];
  for(const [n,m,cert] of certificates){
    const ycap=m<=5?Q(8,3):Q(8);
    let at=0,priced=0,empty=0,worst=null;
    const put=q=>{
      if(q===true){
        empty++;
        return;
      }
      if(cmp(q,one)<=0)throw Error("weak score: "+show(q));
      worst=worst===null?q:min(worst,q);
      priced++;
    };
    for(let k=0;k<=n+m-9;k++)for(let l=0;l<=n+m-9-k;l++){
      const code=cert[at++],yu=min(ycap,sum(fit(m,l)[1]));
      if(Array.isArray(code)){
        let j=3;
        for(const value of code){
          const y=Q(j++,3);
          if(cmp(y,yu)>=0)throw Error("extraneous slab");
          put(score(n,m,k,l,y,min(yu,Q(j,3)),value));
        }
        if(cmp(Q(j,3),yu)<0)throw Error("missing slab");
      }
      else put(score(n,m,k,l,one,yu,code));
    }
    if(at!==cert.length)throw Error("wrong case count");
    output.push({
      n,m,quartilePairs:at,empty,priced,minimum:show(worst)
    });
  }
  return output;
}
if(import.meta.url===new URL("file:"+process.argv[1]).href)console.log(JSON.stringify(replay()));
