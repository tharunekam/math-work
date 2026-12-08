function gcd(a,b){while(b){const t=a%b;a=b;b=t}return a<0n?-a:a}
function Q(n,d=1){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d}if(d===0n)throw Error("zero denominator");const g=gcd(n,d);return [n/g,d/g]}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]), neg=a=>Q(-a[0],a[1]),sub=(a,b)=>add(a,neg(b)),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),le=(a,b)=>a[0]*b[1]<=b[0]*a[1],fmt=a=>a[0]+"/"+a[1];
const one=Q(1),two=Q(2),mu=(q,x,A)=>add(mul(mul(sub(one,q),sub(one,x)),A),sub(mul(two,x),one));

function energyCheck(){
 const q=t=>sub(one,div(mul(Q(18),mul(t,t)),sub(Q(25),mul(Q(10),t))));
 const high=[[Q(279,314),24,30,11],[Q(9,10),3,10,7],[Q(31,34),11,48,36],[Q(14,15),391,2493,2014],[Q(2841,3016),22232,163248,134765],[Q(859,908),356,2742,2279]];
 const top=high.map(([x,n,a,b])=>div(Q(n),sub(mul(Q(a),x),Q(b))));
 if(top.some(a=>le(Q(8,5),a))) throw Error("unexcluded high row");
 const bounds=[];
 for(const t of [Q(3,8),Q(2,5)]){
   const xstar=sub(one,mul(Q(3,10),t));
   const u4=x=>add(div(mul(mul(sub(one,t),Q(12)),sub(one,x)),sub(mul(Q(4),x),one)),sub(mul(Q(4),x),Q(3)));
   const low=[sub(one,t),mu(t,Q(19,25),Q(30,13)),mu(t,Q(7,9),Q(75,34)),mu(t,Q(4,5),Q(81,40)),mu(t,Q(4,5),Q(15,8)),mu(t,Q(5,6),Q(9,5)),u4(Q(5,6))];
   if(!le(Q(7,8),xstar)||!le(xstar,Q(279,314))||fmt(u4(xstar))!==fmt(q(t))||low.some(a=>!le(a,q(t))))throw Error("fourth moment comparison");
   bounds.push({theta:fmt(t),cutoff:fmt(xstar),mu:fmt(q(t)),lower_sigma_bounds:low.map(fmt)});
 }
 const examples=[Q(379,1000),Q(19,50),Q(39,100),Q(2,5)].map(t=>({theta:fmt(t),window_exponent:fmt(mul(two,t)),mu:fmt(q(t)),exception_exponent:fmt(mul(two,sub(q(t),t)))}));
 return {theta_interval:["3/8","2/5"],upper_tail:top.map(fmt),endpoint_certificate:bounds,examples,exit:0};
}
if (typeof module!=="undefined")module.exports={energyCheck};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(energyCheck(),null,2));
