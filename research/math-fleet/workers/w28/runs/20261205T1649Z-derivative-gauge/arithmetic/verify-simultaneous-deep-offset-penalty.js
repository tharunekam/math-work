"use strict";
function abs(a){return a<0n?-a:a}
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
class Q{
 constructor(a,b=1n){a=BigInt(a);b=BigInt(b);const g=gcd(a,b);this.a=a/g;this.b=b/g;if(this.b<0n){this.a=-this.a;this.b=-this.b}}
 add(v){return new Q(this.a*v.b+v.a*this.b,this.b*v.b)}
 sub(v){return new Q(this.a*v.b-v.a*this.b,this.b*v.b)}
 mul(v){return new Q(this.a*v.a,this.b*v.b)}
 div(v){return new Q(this.a*v.b,this.b*v.a)}
 le(v){return this.a*v.b<=v.a*this.b}
 eq(v){return this.a===v.a&&this.b===v.b}
}
const q=(a,b=1)=>new Q(a,b),zero=q(0),one=q(1),quarter=q(1,4),threeQ=q(3,4);
function ok(v){if(!v)throw Error("check failed")}
const A=q(141,625),B=q(299,250),C=q(159,100);
ok(A.eq(one.sub(q(28,25).mul(q(7,10)).mul(q(7,10))).div(q(2))));
ok(A.sub(B.div(q(16))).eq(q(3017,20000)));
ok(q(1,2000).le(q(3017,20000).sub(q(8,61))));
let counts=0,globalRows=0;
for(let i=0;i<1600;i++){
 const t=q(32+i,16),L=A.mul(t).sub(B).add(C.div(t)).div(t.sub(threeQ));
 ok(q(1,2000).le(L));globalRows++;
}
for(let k=4;k<=14;k++){
 const a=q(1,2n**BigInt(k+3)),b=q(1,2n**BigInt(k));
 const widthMoment=b.mul(b).sub(a.mul(a)).div(q(2));
 const level=q(1,10).div(widthMoment);
 const times=[q(2),q(5),q(16),one.div(b),q(3,2).div(b),one.div(a),q(1000).div(a)];
 for(const t of times){
  const cut=one.div(t),lo=a.le(cut)?cut:a;let cost=zero;
  if(lo.le(b)){
   const first=t.mul(b.mul(b).sub(lo.mul(lo))).div(q(2));
   cost=level.mul(first.add(quarter.mul(b.sub(lo)))).div(t.sub(threeQ));
  }
  const L=A.mul(t).sub(B).add(C.div(t)).div(t.sub(threeQ));
  ok(cost.le(q(8,61)));ok(q(1,2000).le(L.sub(cost)));counts++;
 }
}
console.log(JSON.stringify({exactGlobalRows:globalRows,exactIntervalPenaltyRows:counts,deepRowLower:"3017/20000",maximumAddedRow:"8/61",sharpBudget:"141/625",result:"pass"}));
