// Exact certificate. Run with node check-signed-offset-frontier.mjs.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b];}return a;}
function F(n,d=1){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return [n/g,d/g];}
function add([a,b],[c,d]){return F(a*d+b*c,b*d);}
function neg([a,b]){return [-a,b];}
function sub(a,b){return add(a,neg(b));}
function mul([a,b],[c,d]){return F(a*c,b*d);}
function div([a,b],[c,d]){return F(a*d,b*c);}
function square(a){return mul(a,a);}
const grid=1000000000000n;
function upperGrid([n,d]){if(n<0n)throw Error('expected a nonnegative integral');return F((grid*n+d-1n)/d,grid);}
function show([n,d]){return n+'/'+d;}
function lowMillionths([n,d]){return String(1000000n*n/d);}
const one=F(1),two=F(2),fourth=F(1,4),threeFourth=F(3,4);
const b=F(5667,10000); // strictly above 17/30
const baseBins=64;
const u=t=>div(one,sub(two,t));
function prove(a,L,margin,highOnly=false){
 const bins=highOnly&&show(a)==='1/4'&&show(L)==='21/10'?512:baseBins;
 let linear=F(0),constant=F(0);
 function integrate(k,l,r){
   constant=add(constant,upperGrid(mul(mul(fourth,k),sub(r,l))));
   linear=add(linear,upperGrid(div(mul(k,sub(square(r),square(l))),two)));
 }
 integrate(one,u(b),one);
 // Subtracting primitive at u=1/s contributes the separate term -3L/(4s).
 integrate(L,F(0),u(a));
 let t=a;
 for(let j=1;j<=bins;j++){
   const t1=add(a,mul(sub(b,a),F(j,bins)));
   integrate(div(two,t),u(t),u(t1));
   t=t1;
 }
 const coeffA=sub(sub(one,margin),linear);
 const coeffB=neg(add(mul(threeFourth,sub(one,margin)),constant));
 const coeffC=mul(threeFourth,L);
 const negDisc=sub(mul(F(4),mul(coeffA,coeffC)),square(coeffB));
 const q2=add(add(mul(F(4),coeffA),mul(two,coeffB)),coeffC);
 const slope2=add(mul(F(4),coeffA),coeffB);
 if(coeffA[0]<=0n)throw Error('quadratic leading coefficient');
 if(highOnly){
   const fallback=add(constant,mul(threeFourth,linear));
   if(sub(F(13,10),fallback)[0]<=0n)throw Error('raw loss exceeds the displayed bound');
   return {a:show(a),L:show(L),margin:show(margin),witness:'leading_coefficient',bins,leading_lower_millionths:lowMillionths(coeffA),raw_loss_upper_millionths:String((1000000n*fallback[0]+fallback[1]-1n)/fallback[1])};
 }
 let witness,slacks;
 if(negDisc[0]>0n){witness='negative_discriminant';slacks=[negDisc];}
 else if(q2[0]>0n&&slope2[0]>=0n){witness='increasing_at_2';slacks=[q2,slope2];}
 else throw Error('failed quadratic certificate '+show(a)+','+show(L));
 return {a:show(a),L:show(L),margin:show(margin),witness,leading_lower_millionths:lowMillionths(coeffA),slacks_lower_millionths:slacks.map(lowMillionths)};
}
const cases=[
 [F(5,9),F(21,10),F(1,2500)],
 [F(17,32),F(2),F(1,250)],
 [F(1,2),F(19,10),F(1,1200)],
 [F(9,20),F(3,2),F(1,60)],
 [F(2,5),F(1),F(1,140)],
 [F(13,50),F(21,10),F(1,200),true],
 [F(1,4),F(21,10),F(1,1000),true],
 [F(1,4),F(2),F(1,100),true],
 [F(1,5),F(3,2),F(1,50),true],
 [F(1,7),F(1),F(1,500),true]
];
console.log(JSON.stringify({PNT_cutoff:show(b),default_BT_exponent_bins:baseBins,cases:cases.map(args=>prove(...args))},null,2));
