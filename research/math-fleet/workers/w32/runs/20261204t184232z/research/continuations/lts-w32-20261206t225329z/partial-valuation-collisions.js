function collisions(){
const blocks=[[[5,2,1],[13,3,2],[17,4,1]],[[29,5,2],[37,6,1],[41,5,4]],[[73,8,3],[89,8,5],[97,9,4]]],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([a,b])=>a*a+b*b, dot=(a,b)=>a[0]*b[0]+a[1]*b[1],gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a},v=(a,p)=>{if(!a)throw Error("zero");let c=0;while(a%p===0n){a/=p;c++}return c},sq=(a,b)=>norm([a[0]-b[0],a[1]-b[1]]);
let witnesses=[],checks=0;
for(let k=1;k<=3;k++){
const slots=blocks.slice(0,k).flat(),ps=slots.map(s=>BigInt(s[0])),Q=ps.reduce((x,y)=>x*y,1n),P=Q*Q;
const tagpoint=bits=>slots.reduce((z,[p,x,y],j)=>{let w=[BigInt(x),BigInt(bits[j]?-y:y)];return mul(z,mul(w,w))},[1n,0n]);
const s=Array(3*k).fill(0),zs=tagpoint(s);
for(let i=1;i<4**k;i++){
let t=[];for(let j=0;j<k;j++){let q=i>>(2*j)&3;t.push(q&1,q>>1,(q&1)^(q>>1))}
const zt=tagpoint(t),d=dot(zs,zt);
let numerator=P*(1n-Q*Q),denominator=2n*(P-Q*d),g=gcd(numerator,denominator);numerator/=g;denominator/=g;if(denominator<0n){denominator=-denominator;numerator=-numerator}
const a=numerator,b=denominator,c=Q*denominator, A=zs.map(x=>a*x), B=zs.map(x=>b*x), C=zt.map(x=>c*x),N=sq(A,B);
if(N===0n||sq(A,C)!==N||new Set([A,B,C].map(x=>x.join(","))).size!==3)throw Error("collision");
for(let j=0;j<ps.length;j++){if(v(a,ps[j])!==t[j]||v(b,ps[j])!==0||v(c,ps[j])!==1||N%(ps[j]**2n)!==0n)throw Error("valuation");checks++}
witnesses.push({k,t,a:String(a),b:String(b),c:String(c),A:A.map(String),B:B.map(String),C:C.map(String),N:String(N)})
}}
return {checks,count:witnesses.length,witnesses};
}
console.log(JSON.stringify(collisions(),null,2));
