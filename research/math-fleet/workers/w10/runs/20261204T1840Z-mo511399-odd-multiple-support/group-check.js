// Standalone exact BigInt cross-check using the chord-and-tangent group law.
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
function F(n,d=1n){if(d<0n){n=-n;d=-d}const g=gcd(n,d);return[n/g,d/g]}
const add=(x,y)=>F(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const sub=(x,y)=>F(x[0]*y[1]-y[0]*x[1],x[1]*y[1]);
const mul=(x,y)=>F(x[0]*y[0],x[1]*y[1]);
const div=(x,y)=>F(x[0]*y[1],x[1]*y[0]);
function plus(P,Q,B,L){
  if(!P)return Q;if(!Q)return P;
  const [x,y]=P,[u,v]=Q;
  let m;
  if(x[0]===u[0]&&x[1]===u[1]){
    if(add(y,v)[0]===0n)return null;
    m=div(add(add(mul([3n,1n],mul(x,x)),mul(mul([2n,1n],B),x)),L),mul([2n,1n],y));
  }else{m=div(sub(v,y),sub(u,x))}
  const X=sub(sub(sub(mul(m,m),B),x),u);
  return [X,sub(mul(m,sub(x,X)),y)];
}
const rows5=[],rows7=[];let count=0;
for(let a=1;a<=64;a++)for(let b=a+1;a*b<4096;b++){
  const p=a*b, upper=10+Math.floor(Math.sqrt(28*p+120));
  for(let u=1;u<=upper;u++){
    const C=BigInt(p*(a+b+u)),D=BigInt(u*u-4*p);
    const T=BigInt(u)*BigInt(u+2*a)*BigInt(u+2*b);
    if(D===0n||8n*T%(D*D)!==0n)continue;
    count++;
    const c=a+b+u,B=F(BigInt(a*b+b*c+c*a)),L=F(C*BigInt(a+b+c)),P=[F(0n),F(C)];
    const P2=plus(P,P,B,L),P3=plus(P,P2,B,L),P5=plus(P2,P3,B,L),P7=plus(P2,P5,B,L);
    const coord=Q=>Q?div(Q[0],F(C)):null;
    const x3=coord(P3);
    if(!x3||x3[1]!==1n||x3[0]!==8n*T/(D*D))throw Error("inconsistent 3P");
    for(const [i,Q]of[[5,P5],[7,P7]]){
      if(i===5&&p>=1024)continue;
      const x=coord(Q);if(x&&x[1]===1n&&x[0]>0n)(i===5?rows5:rows7).push([a,b,c,String(x3[0]),String(x[0])]);
    }
  }
}
if(count!==18062||JSON.stringify(rows5)!=='[[3,8,35,"1","1"]]'||rows7.length)throw Error("failed");
console.log(JSON.stringify({count,rows5,rows7}));
