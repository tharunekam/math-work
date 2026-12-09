'use strict';
// Q3[t]/(t^6-3). For an integral degree<6 representative, its distinct residue-class
// exponents make min_i(6*v3(c_i)+i) the exact integer-valued valuation.
const add=(a,b)=>a.map((x,i)=>x+b[i]),neg=a=>a.map(x=>-x),sub=(a,b)=>add(a,neg(b));
const mono=(i,a)=>Array.from({length:6},(_,j)=>j===i?BigInt(a):0n);
const ord=a=>Math.min(...a.map((x,i)=>{if(x===0n)return Infinity;let n=0;while(x%3n===0n){n++;x/=3n;}return 6*n+i;}));
let wild=0,tame=0,atRoot=0,checked=0;
for(let shift=-5;shift<=5;shift++)for(let u=-7;u<=7;u++){
 if(u%3===0)continue;
 const anchor=mono(0,shift),rs=[anchor,add(anchor,mono(3,u)),add(anchor,mono(3,-u))];
 if(rs.some((r,i)=>rs.some((s,j)=>i!==j&&ord(sub(r,s))!==3)))throw Error('pair radius');
 for(let j=0;j<3;j++)for(let k=0;k<6;k++)for(let a=-8;a<=8;a++){
   const c=add(rs[j],mono(k,a)),rads=rs.map(r=>ord(sub(c,r))),sum=rads.reduce((x,y)=>x+y,0);
   if(sum===6){if(!rads.every(x=>x===2))throw Error('wild');wild++;}
   if(sum>=12){if(rads.filter(x=>x>=6).length!==1||rads.filter(x=>x===3).length!==2)throw Error('tame');tame++;}
   if(!Number.isFinite(sum))atRoot++;
   checked++;
 }
}
console.log(JSON.stringify({field:'Q3[t]/(t^6-3)',valuationsScaledBy:6,centreTests:checked,wildCubicProfiles:wild,tameDistinguishedProfiles:tame,centresEqualToRoot:atRoot}));
