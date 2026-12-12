// Necessary arithmetic relaxation, not a geometric construction.
import assert from "node:assert/strict";
const C=n=>n*(n-1)/2;
const chart=[];
for(let v=0;v<=6;v++){
 let a=0,c=0,d=0;
 for(let p=0;4*p<=3*v;p++)for(let t=0;4*p+3*t<=3*v;t++){
  a=Math.max(a,C(p));c=Math.max(c,p*t);d=Math.max(d,C(p)+p*t);
 }
 chart.push([a,c,d]);
}
assert.deepEqual(chart,[[0,0,0],[0,0,0],[0,0,0],[1,1,1],[3,2,3],[3,4,6],[6,6,9]]);
for(let u=0;u<=1;u++)for(let e=0;e<=3;e++){
 let v=2+u+e;
 assert((u+e)*Math.floor(3*v/4)<=2*u+[0,4,7,14][e]);
 assert(chart[v][0]<=u+2*e);
 assert(chart[v][1]<=u+2*e);
 assert(chart[v][2]<=u+3*e);
}
let count=0, best={}, endpoints=[];
for(const U of [0,1,2,3,4,5,8])
for(let n5=0;n5<=1;n5++)for(let n4=0;n4<=11;n4++)
for(let n3=0;n3<=15;n3++)for(let n2=0;n2<=22;n2++){
 const n1=45-5*n5-4*n4-3*n3-2*n2;
 if(n1<0)continue;
 const h=n4+n5;
 if(n5&&(U!==8||n4>3))continue;
 if(n4&&U+3<5)continue;
 if(h&&n3+h-1>U+3)continue;
 if(5*n4+9*n5>2*U+14)continue;
 if(C(h)>U+(U===8?5:6))continue;
 if(h*n3>U+(U===8?5:6))continue;
 if(C(h)+h*n3>U+(U===8?8:9))continue;
 const a=n1+n4,b=n2+n5;
 if((a+b>0&&a+b<6)||(a+b===6&&(a!==3||b!==3)))continue;
 const D=n2+3*n3+6*n4+10*n5;
 const M=126+9*U+3*Math.floor((24-3*U)/2)+27;
 if(4*D+(a+b===6?33:0)>M)continue;
 count++;
 const key=h?(n5?"five":"four"):"small";
 best[key]=Math.max(best[key]??0,D);
 if(D===45&&h)endpoints.push([U,n1,n2,n3,n4,n5]);
}
assert.equal(count,3201);
assert.deepEqual(best,{small:45,four:44,five:45});
assert.deepEqual(endpoints,[[8,3,2,11,0,1],[8,0,11,2,3,1]]);
console.log(JSON.stringify({chart,count,best,endpoints}));
