import {rat, add, sub, mul, div, zero, one, fmt, sqrtRat, pdiv, minus, symbolicFiber, subF, negF} from "./regular-group.mjs";

const order = 8;
const scalar = n => rat(BigInt(n));
const series = rows => Array.from({length:order + 1}, (_, i) => rows[i] || zero);
const constant = value => series([value]);
const scale = (u, h) => u.map(q => mul(q, h));
const plus = (u, v) => u.map((q,i) => add(q,v[i]));
function product(u,v) {
  return u.map((_,n) => {
    let sum = zero;
    for (let j=0;j<=n;j++) sum=add(sum,mul(u[j],v[n-j]));
    return sum;
  });
}
function inverse(u) {
  const v=series([]); v[0]=div(one,u[0]);
  for(let n=1;n<=order;n++) {
    let sum=zero;
    for(let j=1;j<=n;j++)sum=add(sum,mul(u[j],v[n-j]));
    v[n]=div(sub(zero,sum),u[0]);
  }
  return v;
}
function positiveRoot(u) {
  const v=series([]); v[0]=sqrtRat(u[0]);
  if(!v[0])throw Error("leading square");
  for(let n=1;n<=order;n++){
    let sum=zero;
    for(let j=1;j<n;j++)sum=add(sum,mul(v[j],v[n-j]));
    v[n]=div(sub(u[n],sum),mul(scalar(2),v[0]));
  }
  return v;
}
function shift(u,j) {return series(Array(j).fill(zero).concat(u));}
const reversed=f=>series(f.slice().reverse());
function logSeries(x,b,c) {
  const degree=x.length-1;
  if(degree%2)throw Error("odd degree");
  const q=shift(inverse(positiveRoot(reversed(x))),degree/2);
  const inverses=[constant(one),shift(inverse(reversed(b)),b.length-1),shift(inverse(reversed(c)),c.length-1)];
  // The coefficient of v^(2j) in the integrand is itself a z-series.
  let integrand=[constant(one)];
  for(const base of inverses) {
    const factor=[constant(one)];
    for(let j=1;j<=order/2;j++){
      factor.push(scale(product(factor[j-1],base),rat(BigInt(1-2*j),BigInt(2*j))));
    }
    const next=Array.from({length:1+order/2},()=>series([]));
    for(let i=0;i<integrand.length;i++)for(let j=0;i+j<next.length;j++){
      next[i+j]=plus(next[i+j],product(integrand[i],factor[j]));
    }
    integrand=next;
  }
  let out=series([]),power=q;
  const qs=product(q,q);
  for(let j=0;j<integrand.length;j++){
    out=plus(out,scale(product(power,integrand[j]),rat(1n,BigInt(2*j+1))));
    power=product(power,qs);
  }
  return out;
}
function checkCurve(d) {
  const b=d.b.map(scalar),c=d.c.map(scalar);
  const [regular,rem]=pdiv(minus(minus(c,b),[one]),b);
  if(rem.length)throw Error("regular mark");
  const sections=d.marks.map(f=>f.map(scalar));
  if(d.name==="Changing")sections.push(regular);
  const logs=sections.map(x=>logSeries(x,b,c));
  const tests=d.name==="Changing"?
    [[[1,0,0,0],1,"1/3"],[[1,-1,0,0],2,"2/9"],[[1,1,-4,0],3,"1/27"],[[0,0,0,1],5,"1/324"]]:
    [[[1,0,0],1,"1"],[[0,1,0],2,"1"],[[0,1,-1],3,"2"]];
  for(const [vec,ord,lead] of tests){
    const z=logs.reduce((s,l,j)=>plus(s,scale(l,scalar(vec[j]))),series([]));
    if(z.findIndex(v=>v.a!==0n)!==ord||fmt(z[ord])!==lead)throw Error("leading logarithm");
  }
  if(d.name!=="Changing") {
    const E=symbolicFiber(d),origin=E.mark([0]),[a,b,c]=d.marks.map(E.mark);
    const neg=q=>[q[0],negF(q[1])], difference=E.plus(c,neg(b));
    const rel=d.name==="Sadowski"?E.plus(E.plus(origin,origin),neg(difference)):E.plus(E.plus(origin,a),neg(difference));
    if(d.name==="Sadowski"?rel!==null:!rel||rel[1].n.length||rel[0].n.map(fmt).join(",")!==d.b.map(t=>String(-t)).join(","))throw Error("regular mark relation");
    const x=E.tx(origin,2);
    if(x.d.map(fmt).join(",")!=="1"||x.n.map(fmt).join(",")!==regular.map(fmt).join(","))throw Error("regular torsion translate");
  }
  const productLead=mul(b.at(-1),c.at(-1));
  if((b.length+c.length)%2||!sqrtRat(productLead))throw Error("square-gap leading term");
  return {family:d.name,jetOrders:tests.map(a=>a[1]),leadingCoefficients:tests.map(a=>a[2]),degreeB:b.length-1,leadingB:fmt(b.at(-1))};
}

const families=[{"name":"Sadowski","b":[2,0,1],"c":[-1,0,1,0,5,0,4,0,1],"marks":[[1,0,1],[0,-2,3,-2,1],[0,2,3,2,1]]},{"name":"Andrasek","b":[1,0,-3,0,1],"c":[-3,0,13,0,-7,0,1],"marks":[[-1,0,1],[-1,6,-3,-2,1],[-1,-6,-3,2,1]]},{"name":"Changing","b":[-1,0,12],"c":[4,0,-315,0,8991,0,-107649,0,590004,0,-1434672,0,1259712],"marks":[[0,-6,9],[0,6,9],[-7,0,36]]}];
for(const d of families)console.log(JSON.stringify(checkCurve(d)));
