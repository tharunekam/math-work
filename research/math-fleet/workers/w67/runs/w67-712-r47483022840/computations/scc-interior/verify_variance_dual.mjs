function rationals(){
 const b=x=>Array.isArray(x)?x:[BigInt(x),1n],gcd=(x,y)=>y?gcd(y,x%y):x,rat=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}let g=gcd(n<0n?-n:n,d);return[n/g,d/g];},add=(x,y)=>{x=b(x);y=b(y);return rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);},mul=(x,y)=>{x=b(x);y=b(y);return rat(x[0]*y[0],x[1]*y[1]);},sub=(x,y)=>add(x,mul(-1,y)),div=(x,y)=>{y=b(y);return mul(x,rat(y[1],y[0]));},sq=x=>mul(x,x);return{rat,add,mul,sub,div,sq};
}

const {rat,add,mul,sub,div,sq}=rationals();
function certified(a,b,n,m,P=8){
 const h=sub(div(add(a,b),2),add(div(sq(a),mul(6,sub(6,b))),div(sq(b),mul(6,sub(6,a)))));
 const lA=div(mul(n,sq(a)),mul(8,sub(P,b))),lB=div(mul(m,sq(b)),mul(8,sub(P,a)));
 const z=sub(h,add(lA,lB));
 if(sub(z,1)[0]<0n)throw Error("negative bound");
 const f=x=>x[0].toString()+"/"+x[1].toString();
 return {a:f(a),b:f(b),n,m,cutA:f(div(a,sub(P,b))),cutB:f(div(b,sub(P,a))),bound:f(z)};
}
const cases=[
 certified(rat(40,37),rat(40,37),0,0),
 certified(rat(8,7),rat(8,7),2,0),
 certified(rat(4,3),rat(4,3),6,0),
 certified(rat(8,5),rat(8,5),8,0),
 certified(rat(47,30),rat(47,30),8,0),
 certified(rat(5,2),rat(1),3,7),
 certified(rat(7,4),rat(7,4),8,0),
 certified(rat(2),rat(2),8,0)];

console.log(JSON.stringify(cases,null,2));
