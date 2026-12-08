function gcd(a,b){while(b){const t=a%b;a=b;b=t}return a<0n?-a:a}
function Q(n,d=1){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d}if(d===0n)throw Error("zero denominator");const g=gcd(n,d);return [n/g,d/g]}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]), neg=a=>Q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],fmt=a=>a[0]+"/"+a[1];
const one=Q(1),two=Q(2),mu=(q,x,A)=>add(mul(mul(sub(one,q),sub(one,x)),A),sub(mul(two,x),one));
function calculate(){
 const high=[[Q(279,314),24,30,11],[Q(9,10),3,10,7],[Q(31,34),11,48,36],[Q(14,15),391,2493,2014],[Q(2841,3016),22232,163248,134765],[Q(859,908),356,2742,2279]];
 const hi=high.map(([x,n,a,b])=>div(Q(n),sub(mul(Q(a),x),Q(b))));
 if(hi.some(x=>le(Q(13,8),x)))throw Error("upper tail not excluded");
 const bounds=[];
 for(const t of [Q(5,13),Q(2,5)]){
   const crit=sub(one,mul(Q(3,10),t));
   const left=[[Q(4,5),Q(30,13)],[Q(4,5),Q(15,8)],[Q(7,8),Q(12,7)]];
   for(const [x,a] of left){if(!le(mu(t,x,a),crit))throw Error("endpoint exceedance")}
   const aa=div(Q(3),sub(mul(Q(10),crit),Q(7)));
   if(fmt(mu(t,crit,aa))!==fmt(crit) || fmt(aa)!==fmt(div(one,sub(one,t))))throw Error("intersection");
   bounds.push({theta:fmt(t),sigma_star:fmt(crit),endpoint_bounds:left.map(([x,a])=>fmt(mu(t,x,a)))})
 }
 const registry=[Q(77,200),Q(39,100),Q(2,5)].map(t=>({theta:fmt(t),root_window_exponent:fmt(mul(two,t)),exceptional_root_exponent:fmt(sub(two,mul(Q(13,5),t)))}));
 return {endpoints:bounds,high_sigma_upper_endpoints:hi.map(fmt),examples:registry,exit:0}
}

console.log(JSON.stringify(calculate(),null,2));
