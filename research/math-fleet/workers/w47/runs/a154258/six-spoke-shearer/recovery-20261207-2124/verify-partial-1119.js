"use strict";
const fs=require("node:fs");
const packet=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
function sqrt(n){if(n===0n)return 0n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
let results=[],prior=BigInt(packet.subject);
for(const {order,link} of packet.path){
 const [n,q,a,b,x,y]=["n","q","a","b","x","y"].map(k=>BigInt(link[k]));const mod=z=>(z%n+n)%n;
 if(n!==prior||BigInt(order.N)!==n||BigInt(order.q)!==q||n<=q||q<=2n*sqrt(n)+1n||gcd(6n,n)!==1n)throw Error("link chaining/bound failure");
 if(gcd(4n*a*a*a+27n*b*b,n)!==1n||mod(y*y-x*x*x-a*x-b)!==0n)throw Error("curve failure");
 let divisions=0,points=0;
 const inv=z=>{let A=mod(z),B=n,u=1n,v=0n;while(B){let k=A/B;[A,B]=[B,A-k*B];[u,v]=[v,u-k*v]}if(A!==1n)throw Error("nonunit denominator");divisions++;return mod(u)};
 const add=(P,Q)=>{if(P===null)return Q;if(Q===null)return P;let [x1,y1]=P,[x2,y2]=Q;if(x1===x2&&mod(y1+y2)===0n)return null;let s;if(x1===x2){if(y1!==y2)throw Error("ambiguous x");s=mod((3n*x1*x1+a)*inv(2n*y1))}else s=mod((y2-y1)*inv(x2-x1));let X=mod(s*s-x1-x2),Y=mod(s*(x1-X)-y1);if(mod(Y*Y-X*X*X-a*X-b)!==0n)throw Error("point closure");points++;return [X,Y]};
 let acc=null,cur=[mod(x),mod(y)],k=q;while(k){if(k&1n)acc=add(acc,cur);k>>=1n;if(k)cur=add(cur,cur)}if(acc!==null)throw Error("qP not infinity");
 let t=BigInt(order.t),v=BigInt(order.v),D=BigInt(order.D),m=BigInt(order.m);if(t*t+D*v*v!==4n*n||m%q!==0n)throw Error("order discovery relation");
 results.push({n_digits:String(n).length,q_digits:String(q).length,D:order.D,denominator_units:divisions,finite_points_checked:points,point_annihilation:true,discriminant_unit:true,elementary_bound:true,CM_norm_identity:true,order_multiple:true});
 prior=q;
}
console.log(JSON.stringify({links:results,done:packet.done,tail_digits:String(prior).length},null,2));
