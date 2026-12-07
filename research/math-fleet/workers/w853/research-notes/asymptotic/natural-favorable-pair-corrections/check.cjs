"use strict";
function gcd(a,b){if(a<0n)a=-a;while(b){const r=a%b;a=b;b=r;}return a;}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<=0n)throw Error("positive denominator");const d=gcd(a,b);return [a/d,b/d];}
function add([a,b],[c,d]){return q(a*d+c*b,b*d);}
function sub([a,b],[c,d]){return q(a*d-c*b,b*d);}
function mul([a,b],[c,d]){return q(a*c,b*d);}
function pow([a,b],j){return q(a**BigInt(j),b**BigInt(j));}
function rt([a,b]){if(a<0n)throw Error("negative square root");const U=10n**12n,t=a*U*U;let lo=0n,hi=1n;while(hi*hi*b<t)hi*=2n;while(hi-lo>1n){const m=(hi+lo)/2n;if(m*m*b<t)lo=m;else hi=m;}return q(a===0n?0n:hi,U);}
function upper([a,b]){return Number((a*1000000000n+b-1n)/b)/1000000000;}
function ledger(n,K,useEntry,t2,t4,goal){
 const T=q(t2,100000),F=q(t4,100000),O=q(506,1000);
 if(sub(pow(O,4),F)[0]<0n || (K%2))throw Error("spectral or degree bound");
 const root=rt(T),inv=rt(q(1,n)),c=[q(1)],pairs=[q(1)],h=[q(1)],dj=[q(0),q(0)];
 let A=q(1),fac=1n,main=q(1);
 for(let k=1;k<=K;k++){
  if(k>=2){
   const a=useEntry?(k===2?T:k===3?q(66,1000):k===4?q(160,1000):k===5?q(74,1000):q(104,1000)):T;
   dj[k]=mul(rt(a),pow(inv,k-2));
  }
  let cc=q(0);for(let j=2;j<=k;j++)cc=add(cc,mul(dj[j],c[k-j]));
  c[k]=mul(cc,q(1,k));A=mul(A,q(n,n-k+1));fac*=BigInt(k);
  if(k%2)continue;const m=k/2;pairs[m]=mul(pairs[m-1],mul(root,q(1,k)));
  let hNew=q(0);for(let j=1;j<=m;j++)hNew=add(hNew,mul(j===1?T:mul(F,pow(O,2*j-4)),h[m-j]));
  h[m]=mul(hNew,q(1,k));const rem=sub(c[k],pairs[m]);
  const four=m<2?q(0):mul(q(1,4),mul(dj[4],pairs[m-2]));
  const threeThree=m<3?q(0):mul(q(1,18),mul(pow(dj[3],2),pairs[m-3]));
  const other=sub(sub(rem,four),threeThree);if(other[0]<0n)throw Error("partition classification");
  main=add(main,mul(A,add(add(h[m],mul(q(2),mul(rt(mul(h[m],q(fac))),other))),mul(q(fac),pow(rem,2)))));
 }
 const tail=mul(mul(q(7*81),rt(q(K+1))),pow(q(4,7),K+1)),total=add(main,tail);
 if(sub(q(goal,100000),total)[0]<=0n)throw Error("comparison "+n+" "+upper(total)+" "+goal);
 return {minimumOrder:n,degree:K,secondTraceUpper:t2+"/100000",fourthTraceUpper:t4+"/100000",entryPowers:useEntry,evenFiniteUpper:upper(main),tailUpper:upper(tail),totalUpper:upper(total),historicalComparison:goal+"/100000"};
}
const cases=[[125,28,true,31120,6526,120150],[140,30,true,31120,6526,119955],[170,32,true,31100,6523,119755],[200,36,true,31094,6523,119640],[220,38,true,31094,6523,119587],[260,40,true,31094,6523,119511],[315,34,false,31091,6523,119708],[350,36,false,31091,6523,119640],[375,38,false,31091,6523,119601]];
console.log(JSON.stringify({rationalLedgers:cases.map(args=>ledger(...args))},null,2));
