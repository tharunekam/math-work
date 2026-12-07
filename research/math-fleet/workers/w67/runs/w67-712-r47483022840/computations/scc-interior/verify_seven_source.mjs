function rationals(){
 const b=x=>Array.isArray(x)?x:[BigInt(x),1n],gcd=(x,y)=>y?gcd(y,x%y):x,rat=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}let g=gcd(n<0n?-n:n,d);return[n/g,d/g];},add=(x,y)=>{x=b(x);y=b(y);return rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);},mul=(x,y)=>{x=b(x);y=b(y);return rat(x[0]*y[0],x[1]*y[1]);},sub=(x,y)=>add(x,mul(-1,y)),div=(x,y)=>{y=b(y);return mul(x,rat(y[1],y[0]));},sq=x=>mul(x,x);return{rat,add,mul,sub,div,sq};
}

const {rat,add,mul,sub,div,sq}=rationals();
const K=rat(15,4),P=rat(8),theta=rat(5,8),phi=sub(1,theta),delta=rat(1,20),T=rat(8);
const gamma=sub(div(K,2),div(sq(K),12)), h0=sub(div(K,2),div(sq(K),36));
const h= sub(add(h0,mul(delta,sub(1,div(K,12)))),mul(sq(delta),add(rat(1,12),div(T,mul(4,gamma)))));
const C=mul(K,add(div(K,2),delta));
const loss=(n,w,o)=>div(mul(mul(n,sq(w)),C),mul(4,sub(P,mul(o,K))));
const first=loss(3,theta,phi),second=loss(4,phi,theta),lower=sub(sub(h,first),second),margin=sub(lower,1);
if(margin[0]<=0n)throw Error("seven source inequality failed");
const frac=x=>x[0].toString()+"/"+x[1].toString();
const out=Object.fromEntries(Object.entries({gamma,h0,h,C,first,second,lower,margin}).map(([k,x])=>[k,frac(x)]));

console.log(JSON.stringify(out,null,2));
