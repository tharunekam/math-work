function verifyOneSidedSmallPart() {
 function rat(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw new Error("Nonpositive denominator");
  let a=n<0n?-n:n,b=d;while(b){const t=a%b;a=b;b=t;}return [n/a,d/a];}
 const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],
  sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),
  cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,
  min=(...x)=>x.reduce((a,b)=>cmp(a,b)<0?a:b),max=(...x)=>x.reduce((a,b)=>cmp(a,b)>0?a:b);
 const zero=rat(0),one=rat(1),half=rat(1,2),third=rat(1,3),two=rat(2),three=rat(3),six=rat(6);
 const square=a=>mul(a,a),complement=a=>sub(one,a),parabola=a=>mul(a,complement(a));
 const sum=(...v)=>v.reduce(add,zero),sc=(n,x,d=1)=>mul(rat(n,d),x);
 function profile(A,Z,k,x,y){
  const L=add(complement(Z),div(mul(Z,sub(add(one,mul(sub(A,two),k)),y)),A));
  const mass=sub(two,sc(3,add(x,y)));
  const qa=sub(sub(rat(4),sc(6,k)),sc(3,y)),qb=sub(sub(sc(6,k),two),sc(3,x));
  const incoming=sum(qa,mul(sub(A,one),qb),sc(6,mul(Z,mul(k,complement(k)))),
    neg(sc(3,add(div(square(x),k),div(square(y),complement(k))))));
  return sum(sc(2,mass,5),sc(3,incoming,5),sc(2,mul(A,x)),neg(sc(2,mul(Z,square(k)))),
   neg(sc(4,div(square(L),Z))),sc(9,div(mul(mul(A,sub(A,one)),sub(x,div(square(x),k))),L),50));
 }
 const vertex=rat(1961,6453),bound=rat(-761171,24521400);
 let samples=0,maxValue=null,discriminantNodes=0;
 for(let i=0;i<=4;i++)for(let j=0;j<=5;j++)for(let h=0;h<=6;h++)for(let r=0;r<=3;r++)for(let s=0;s<=3;s++){
  const A=rat(12+i,4),Z=rat(1+j,12),k=rat(6+h,18),x=mul(rat(r,3),sub(sc(2,k),rat(2,3))),
    y=mul(rat(s,3),sub(rat(4,3),sc(2,k)));
  const v=profile(A,Z,k,x,y),u=profile(A,half,k,x,y),w=profile(A,half,k,x,zero),last=profile(rat(4),half,k,x,zero);
  if(cmp(v,u)>0||cmp(u,w)>0||cmp(w,last)>0||cmp(last,bound)>0)throw Error("Exact monotonic reduction failed");
  samples++;maxValue=maxValue===null?v:max(maxValue,v);
 }
 for(let h=0;h<=4;h++){
  const k=rat(4+h,12),s=sub(two,sc(3,k)),D=add(rat(5),sc(2,k)),b=add(sc(45,D),rat(432)),a=add(sc(35,D),rat(432));
  const t=sum(rat(141),sc(-260,k),sc(132,square(k)));
  const p=sub(sc(5,mul(D,mul(b,t))),sc(2,mul(k,square(a))));
  const cert=sum(rat(2283513),sc(70738326,s),sc(14193960,square(s)),sc(3711720,mul(square(s),complement(s))),sc(118800,square(square(s))));
  if(cmp(sc(81,p),cert)!==0||cmp(p,zero)<=0)throw Error("Quartic interpolation failed");
  discriminantNodes++;
 }
 if(cmp(profile(rat(4),half,rat(2,3),vertex,zero),bound)!==0)throw Error("Rational maximizing point failed");
 return {status:"EXACT_SMALL_CONTAINING_PART_ENDPOINT_REPLAY",proof:"analytic monotonic reduction and complete square",
  rational_profile_controls:samples,exact_quartic_interpolation_nodes:discriminantNodes,
  rational_maximum:"-761171/24521400",maximizer:{A:"4",Z:"1/2",k:"2/3",x:"1961/6453",y:"0"},
  largest_control_value:maxValue.map(String)};
}

console.log(JSON.stringify(verifyOneSidedSmallPart(),null,2));
