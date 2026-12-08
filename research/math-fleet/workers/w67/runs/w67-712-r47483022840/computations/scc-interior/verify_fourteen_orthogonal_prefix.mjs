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
function score(n,m,k,l,xl,xu,yl,yu,code){
  const A=fit(n,k),B=fit(m,l);
  xu=min(xu,sum(A[1]));
  yu=min(yu,sum(B[1]));
  if(cmp(xu,one)<=0||cmp(yu,one)<=0)return true;
  xl=max(xl,add(one,div(one,mul(two,sub(yu,one)))));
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
  const [gA,lA]=surplus(a,xu,pa,yu),[gB,lB]=surplus(b,yu,pb,xu),h=div(sub(six,b),mul(two,a)),j=div(sub(six,a),mul(two,
  b));
  const z0=add(div(one,mul(Q(4),h)),div(one,mul(Q(4),j))),C=add(div(yu,mul(a,h)),div(xu,mul(b,j))),T=add(mul(a,lA),mul(b,
  lB)),z=max(zero,min(Q(1,2),add(z0,div(mul(T,C),two))));
  const moment=add(mul(T,sub(Q(1,2),z)),div(sq(sub(z,z0)),C)),quad=add(div(a,mul(Q(48*m*m),h)),div(b,mul(Q(48*n*n),j)));
  return sum([base,gA,gB,moment,quad]);
}
const forests=[[9,5,[[0,0,0],[0,1,0],[0,2,0],[0,3,0],[0,4,0],[0,5,0],[1,0,1220],[1,1,1220],[1,2,1220],[1,3,1220],[1,4,
1220],[2,0,1220],[2,1,[0,0,1220,1220,1220,1220,1119,1119,1220,1220,0,0,1220,1220,1220,1220,1220,1220,1220,1220,0,0,1220,
1220,1220,1220,1220,1220,1220,1220,0,0,1220,1220,1220,1220,1220,1220,1220,1220,0,0,1220,1220,1220,1220,1220,1220,1220,
1220,0,0,1220,1220,1220,1220,1220,1220,1220,1220,0,0,1220,1220,1220,1220,1220,1220,1220,1220,0,1220,1220,1220,1220,1220,
1220,1220,1220,1220]],[2,2,1220],[2,3,1220],[3,0,1220],[3,1,[0,0,1220,1220,1220,1220,1318,1318,1220,1220,0,0,1220,1220,
1220,1220,1318,1318,1220,1220,0,0,1220,1220,1220,1220,1318,1318,1220,1220,0,0,1220,1220,1220,1220,1515,1318,1220,1220,
0,0,1220,1220,1220,1220,1515,1318,1220,1220,0,0,1220,1220,1220,1220,1318,1220,1220,1220,0,0,1220,1220,1220,1220,1220,
1220,1220,1220,0,1220,1220,1220,1220,1220,1220,1220,1220,1220,0,1220,1220,1220,1220,1220,1220,1220,1220,1220,0,1220,1220,
1220,1220,1220,1220,1220,1220,1220,0,1220,1220,1220,1220,1220,1220,1220,1220,1220,0,1220,1220,1220,1220,1220,1220,1220,
1220,1220,0,1220,1220,1220,1220,1220,1220,1220,1220,1220]],[3,2,1220],[4,0,1220],[4,1,1519],[5,0,1220]]],[7,7,[[0,0,0],
[0,1,0],[0,2,0],[0,3,0],[0,4,0],[0,5,0],[1,0,0],[1,1,0],[1,2,0],[1,3,0],[1,4,0],[2,0,1516],[2,1,1514],[2,2,1318],[2,3,
1318],[3,0,1514],[3,1,[0,0,1517,1717,1716,1714,1909,1909,1812,1813,1615,1516,1318,1519,1220,0,0,1517,1717,1716,1714,1911,
1911,1812,1813,1615,1516,1318,1519,1220,0,0,1517,1717,1615,1814,1909,2210,1812,1813,1615,1516,1318,1519,1220,0,0,1517,
1717,1615,1814,1909,2210,1812,1813,1615,1516,1318,1519,1220,0,0,1517,1717,1615,1614,1909,2210,1512,1514,1615,1517,1318,
1220,1220,0,0,1318,1518,1517,1417,1516,1515,1515,1516,1417,1318,1318,1220,1220,0,0,1318,1519,1519,1519,1318,1318,1318,
1318,1318,1519,1220,1220,1220,0,1519,1519,1519,1519,1519,1519,1519,1519,1519,1519,1220,1220,1220,1220]],[3,2,[0,0,1318,
1318,1318,1517,1517,1516,1516,1616,1716,1716,1716,1715,1615,1516,1518,1519,1220,1220,0,0,1318,1318,1518,1517,1517,1516,
1516,1616,1716,1716,1715,1715,1615,1516,1518,1519,1220,1220,0,0,1318,1318,1518,1517,1517,1516,1516,1616,1716,1715,1715,
1715,1715,1516,1517,1519,1220,1220,0,0,1318,1318,1318,1517,1517,1516,1516,1615,1716,1715,1715,1715,1715,1516,1517,1519,
1220,1220,0,0,1318,1318,1318,1318,1318,1517,1417,1417,1417,1318,1318,1318,1517,1318,1318,1220,1220,1220,0,0,1519,1318,
1318,1519,1318,1318,1318,1318,1318,1318,1220,1220,1220,1220,1220,1220,1220,1220,0,0,1519,1519,1519,1220,1220,1220,1220,
1519,1519,1220,1220,1220,1220,1220,1220,1220,1220,1220,0,1220,1519,1519,1220,1220,1220,1220,1220,1220,1220,1220,1220,
1220,1220,1220,1220,1220,1220,1220]],[4,0,1615],[4,1,1714],[5,0,1516]]],[6,8,[[0,0,0],[0,1,0],[0,2,0],[0,3,0],[0,4,0],
[0,5,0],[1,0,0],[1,1,0],[1,2,0],[1,3,0],[1,4,0],[2,0,1517],[2,1,1518],[2,2,1519],[2,3,1519],[3,0,1813],[3,1,1912],[3,
2,1715],[4,0,1514],[4,1,1615],[5,0,1716]]],[6,9,[[0,0,0],[0,1,0],[0,2,0],[0,3,0],[0,4,0],[0,5,0],[0,6,0],[1,0,0],[1,1,
0],[1,2,0],[1,3,0],[1,4,0],[1,5,0],[2,0,1615],[2,1,1516],[2,2,1518],[2,3,1318],[2,4,1519],[3,0,1911],[3,1,2210],[3,2,
1912],[3,3,1715],[4,0,1812],[4,1,1812],[4,2,1615],[5,0,1714],[5,1,1615],[6,0,1616]]]];
export function replay(){
  const out=[];
  for(const [n,m,roots] of forests){
    let index=0,empty=0,priced=0,scoreMin=null;
    const push=r=>{
      if(r===true){
        empty++;
        return;
      }
      if(cmp(r,one)<=0)throw Error("weak price "+show(r));
      priced++;
      scoreMin=scoreMin===null?r:min(scoreMin,r);
    };
    for(let k=0;k<=n+m-9;k++)for(let l=0;l<=n+m-9-k;l++){
      const [ki,li,c]=roots[index++];
      if(ki!==k||li!==l)throw Error("wrong counts");
      const xu=sum(fit(n,k)[1]),yu=min(m<=5?Q(8,3):Q(8),sum(fit(m,l)[1]));
      if(typeof c==="number"){
        push(score(n,m,k,l,Q(27,10),xu,one,yu,c));
        continue;
      }
      let i=0;
      for(let xi=27;cmp(Q(xi,10),xu)<0;xi++)for(let yi=10;cmp(Q(yi,10),yu)<0;yi++){
        if(typeof c[i]!=="number")throw Error("bad cell");
        push(score(n,m,k,l,Q(xi,10),min(xu,Q(xi+1,10)),Q(yi,10),min(yu,Q(yi+1,10)),c[i++]));
      }
      if(i!==c.length)throw Error("incomplete rectangle");
    }
    if(index!==roots.length)throw Error("trailing cases");
    out.push({
      largerSize:n,smallerSize:m,empty,priced,minimum:show(scoreMin)
    });
  }
  return out;
}
if(import.meta.url===new URL("file:"+process.argv[1]).href)console.log(JSON.stringify(replay()));
