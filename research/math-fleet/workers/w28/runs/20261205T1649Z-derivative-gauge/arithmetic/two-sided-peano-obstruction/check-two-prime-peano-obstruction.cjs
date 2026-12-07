'use strict';
// All theorem exponent checks and ideal identities are rational; floating logs only select conservative search limits.
function ok(v,w){if(!v)throw Error(w);}
function prime(n){if(n<2)return false;if(n%2===0)return n===2;for(let d=3;d*d<=n;d+=2)if(n%d===0)return false;return true;}
function g(a,b){while(b){const z=a%b;a=b;b=z;}return a<0n?-a:a;}
function rat(a,b=1n){const s=g(a,b);return[a/s,b/s];}
const add=(x,y)=>rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const sub=(x,y)=>rat(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
const mul=(x,y)=>rat(x[0]*y[0],x[1]*y[1]); const div=(x,y)=>rat(x[0]*y[1],x[1]*y[0]);
const eq=(x,y)=>x[0]*y[1]===y[0]*x[1],ge=(x,y)=>x[0]*y[1]>=y[0]*x[1];
const one=rat(1n),first=rat(4n,7n),second=rat(3n,7n),slope=sub(rat(2n),first);
const spacing=div(sub(rat(2n),mul(rat(2n),first)),slope);
const delta=rat(1n,500n),moment=rat(5n,4n),grain=div(first,slope);
ok(eq(sub(grain,sub(moment,mul(rat(2n),second))),rat(1n,140n)),'gap count margin');
ok(eq(sub(grain,sub(sub(moment,second),spacing)),rat(5n,28n)),'gap length margin');
ok(ge(rat(1n,140n),delta)&&eq(sub(first,rat(17n,30n)),rat(1n,210n)),'fixed margins');
const lambda=mul(slope,sub(rat(2n),second)),even=div(add(one,slope),sub(lambda,one));
const odd=div(add(even,one),slope);
ok(eq(lambda,rat(110n,49n))&&eq(even,rat(119n,61n))&&eq(odd,rat(126n,61n))&&eq(add(odd,one),rat(187n,61n)),'denominator exponents');
function newIdeal(T,p){return add(T,div(mul(T,sub(T,one)),sub(rat(p),T)));}
const ideals=[];
for(let j=0;j<70;j++)ideals.push(rat(BigInt(1077+301*j),7n));
for(let j=3;j<=24;j++)ideals.push(rat(BigInt(j**3)));
let candidateChecks=0,integerShiftChecks=0,totalWindows=0,worstScaled=0,spacingChecks=0;
let checksum=0n;
for(const T of ideals){
  const tv=Number(T[0])/Number(T[1]),w=tv**(4/7),y=rat(8n,15n),x=mul(y,div(sub(T,one),T));
  const options=[];
  for(let pi=Math.max(2,Math.floor(tv+w)-1);pi<=Math.ceil(tv+2*w)+1;pi++){
    const p=BigInt(pi),u=sub(rat(p),T);
    if(u[0]<=0n||u[0]**7n*T[1]**4n<T[0]**4n*u[1]**7n||u[0]**7n*T[1]**4n>128n*T[0]**4n*u[1]**7n||!prime(pi))continue;
    const Z=newIdeal(T,p),target=add(Z,one);
    let qi=Number((target[0]+target[1]-1n)/target[1]);
    while(!prime(qi))qi++;const q=BigInt(qi);integerShiftChecks+=Number(Z[1]===1n);
    const zz=newIdeal(Z,q),y1=mul(y,rat(p-1n,p)),y2=mul(y1,rat(q-1n,q));
    ok(eq(Z,div(y1,sub(y1,x)))&&eq(zz,div(y2,sub(y2,x)))&&ge(rat(q),target),'two Euler maps');
    if(options.length){
      const prev=options.at(-1),diff=sub(prev.Z,Z);
      const rhs=div(mul(mul(T,sub(T,one)),rat(p-prev.p)),mul(sub(rat(p),T),sub(rat(prev.p),T)));
      ok(eq(diff,rhs),'separation identity');spacingChecks++;
    }
    const overshoot=sub(rat(q),Z);
    const good=overshoot[0]**49n*T[1]**30n<=8n**49n*T[0]**30n*overshoot[1]**49n;
    options.push({p,Z,good,q,zz});candidateChecks++;
  }
  const selected=options.find(v=>v.good);
  ok(selected,'one good pair in this real target window');
  const {p,q,zz}=selected;totalWindows++;
  // A finite rational proxy for both sides of the cylinder bump.
  const v=15n*p*q,prodr=mul(y,mul(rat(p-1n,p),rat(q-1n,q))),r=mul(rat(2n),sub(prodr,x)),width=div(r,rat(100n*v));
  ok(ge(add(x,r),prodr)&&ge(sub(prodr,width),sub(x,r))&&ge(div(one,width),rat(v)),'finite cylinder containment');
  checksum=(checksum*100003n+p*q+zz[0]%1000003n)%((1n<<107n)-1n);
  worstScaled=Math.max(worstScaled,Math.round(1e6*Number(sub(rat(q),selected.Z)[0])/Number(sub(rat(q),selected.Z)[1])/tv**(30/49)));
}
ok(candidateChecks>500&&integerShiftChecks>0&&spacingChecks>100,'coverage');
let pairedWindows=0,pairedPrimes=0,signedChecksum=0n;
for(const T of ideals.filter(T=>Number(T[0])/Number(T[1])>=500)){
  const tv=Number(T[0])/Number(T[1]),w=tv**(4/7);
  let gi=BigInt(Math.ceil(tv**(30/49)));
  while(gi**49n*T[1]**30n<T[0]**30n)gi++;
  while((gi-1n)**49n*T[1]**30n>=T[0]**30n)gi--;
  const G=rat(gi),y=rat(8n,15n),x=mul(y,div(sub(T,one),T));
  const findPrime=(a,b)=>{let z=Number((a[0]+a[1]-1n)/a[1]);while(BigInt(z)*b[1]<=b[0]){if(prime(z))return BigInt(z);z++;}return null;};
  let pm=null;
  for(let pi=Math.floor(tv-2*w)-1;pi<=Math.ceil(tv-w)+1;pi++){
    const u=sub(T,rat(BigInt(pi)));if(u[0]<=0n||!prime(pi))continue;
    const l=u[0]**7n*T[1]**4n,rr=T[0]**4n*u[1]**7n;if(l>=rr&&l<=128n*rr){pm=BigInt(pi);break;}
  }
  ok(pm!==null,'negative intermediate witness');
  let found=false;
  for(let pi=Math.floor(tv+w)-1;pi<=Math.ceil(tv+2*w)+1;pi++){
    const p=BigInt(pi),u=sub(rat(p),T);if(u[0]<=0n||!prime(pi))continue;
    const val=u[0]**7n*T[1]**4n,base=T[0]**4n*u[1]**7n;
    if(val<base||val>128n*base)continue;
    const Z=newIdeal(T,p),qplus=findPrime(add(Z,G),add(Z,mul(rat(2n),G))),qminus=findPrime(sub(Z,mul(rat(2n),G)),sub(Z,G));
    if(qplus===null||qminus===null)continue;
    const yp=mul(y,rat(p-1n,p)),ym=mul(y,rat(pm-1n,pm)),yp2=mul(yp,rat(qplus-1n,qplus)),ym2=mul(yp,rat(qminus-1n,qminus));
    ok(ge(yp,x)&&ge(x,ym)&&ge(yp2,x)&&ge(x,ym2),'both two-level signs');
    const d1=sub(yp2,x),d2=sub(x,ym2);ok(ge(mul(rat(4n),d1),d2)&&ge(mul(rat(4n),d2),d1),'common scale');
    pairedPrimes++;signedChecksum=(signedChecksum*10007n+p*qplus*qminus)%((1n<<107n)-1n);found=true;
  }
  ok(found,'at least one simultaneous pair');pairedWindows++;
}
console.log(JSON.stringify({pairedWindows,pairedPrimes,signedChecksum:String(signedChecksum),realTargetWindows:totalWindows,candidateChecks,spacingChecks,integerSecondTargets:integerShiftChecks,
 worstFirstGoodGapRatioTimesMillion:worstScaled,checksum:String(checksum),blockGrowth:'110/49',blockEnd:'119/61',intermediate:'126/61',allRadii:'187/61'},null,2));
