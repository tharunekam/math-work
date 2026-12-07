function rationals(){
 const b=x=>Array.isArray(x)?x:[BigInt(x),1n],gcd=(x,y)=>y?gcd(y,x%y):x,rat=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}let g=gcd(n<0n?-n:n,d);return[n/g,d/g];},add=(x,y)=>{x=b(x);y=b(y);return rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);},mul=(x,y)=>{x=b(x);y=b(y);return rat(x[0]*y[0],x[1]*y[1]);},sub=(x,y)=>add(x,mul(-1,y)),div=(x,y)=>{y=b(y);return mul(x,rat(y[1],y[0]));},sq=x=>mul(x,x);return{rat,add,mul,sub,div,sq};
}

const {rat,add,sub,mul,div,sq}=rationals();
const bin=(n,k)=>k<0||k>n?0:k===0||k===n?1:bin(n-1,k-1)+bin(n-1,k);
const pow=(a,i)=>{let s=rat(1);while(i--)s=mul(s,a);return s};
const frac=a=>a[0]+"/"+a[1];
function bern(power,lo,hi){
 const n=power.length-1,span=sub(hi,lo),converted=Array.from({length:n+1},()=>rat(0));
 for(let k=0;k<=n;k++)for(let j=0;j<=k;j++)converted[j]=add(converted[j],mul(power[k],mul(bin(k,j),mul(pow(lo,k-j),pow(span,j)))));
 const v=converted.map((_,i)=>{let z=rat(0);for(let j=0;j<=i;j++)z=add(z,div(mul(converted[j],bin(i,j)),bin(n,j)));return z;});
 if(v.some(x=>x[0]<0n))throw Error("negative Bernstein coefficient");
 return v.map(frac);
}
const charts={
  asymmetric:bern([rat(-256,729),rat(0),rat(4),rat(-4)],rat(1,2),rat(8,9)),
  smallPart:bern([rat(-21),rat(49),rat(-40),rat(12)],rat(1),rat(4,3)),
  gainFirst:bern([rat(-4),rat(7,2)],rat(8,7),rat(15,8)),
  gainLast:bern([rat(-4),rat(29,4),rat(-2)],rat(15,8),rat(5,2)),
  overflowPrice:bern([rat(4),rat(0),rat(-1,2)],rat(1),rat(5,2)),
  squareStationary:bern([rat(11,4),rat(-8),rat(5)],rat(0),rat(1,2)),
  linearStationary:bern([rat(11,4),rat(-15,2),rat(4)],rat(0),rat(1,2))
};
let weightedModels=0,capTests=0,capTestsWithSquare=0;
for(let na=1;na<=3;na++)for(let nb=1;nb<=3;nb++)for(let mask=0;mask<2**(na*nb);mask++)for(let seed=0;seed<7;seed++){
 const f=(i,j)=>(mask>>(nb*i+j))&1,sum=a=>a.reduce((u,v)=>u+v,0);
 const p=Array.from({length:na},(_,i)=>1+(i*i+seed*i+2*seed)%4),q=Array.from({length:nb},(_,i)=>1+(i*i+seed*i+3*seed)%5);
 const A=sum(p),B=sum(q),L=A+B,U=p.map((_,i)=>sum(q.map((v,j)=>v*f(i,j)))),V=q.map((_,j)=>sum(p.map((v,i)=>v*(1-f(i,j)))));
 let Q=0;
 for(let i=0;i<na;i++)for(let k=0;k<i;k++)for(let j=0;j<nb;j++)for(let l=0;l<j;l++)if(f(i,j)===f(k,l)&&f(i,l)===f(k,j)&&f(i,j)!==f(i,l))Q+=p[i]*p[k]*q[j]*q[l];
 const W=sum(q.map((v,j)=>v*V[j]*(A-V[j])));
 for(let t=1;t<=24;t++){
  const m=(weights,outs,exp,sign)=>sum(outs.map((u,i)=>weights[i]*Math.max(0,sign*(u-t))**exp));
  const x=m(p,U,1,-1),y=m(q,V,1,-1),d=m(p,U,2,-1),e=m(q,V,2,-1),u=m(p,U,1,1),v=m(q,V,1,1),Xb=m(q,V,2,1);
  if(W!==A*t*t-(A-t)*y-t*x-e+t*u+(A-t)*v-Xb)throw Error("outgoing-moment identity");
  if(Math.max(...U,...V)<=t){if(3*t*(d+e)+8*Q<t*(t**3-Math.max(0,t-L)**3))throw Error("bounded-outgoing theorem");capTests++;if(Q)capTestsWithSquare++;}
 }
 weightedModels++;
}
const result={charts,weightedModels,capTests,capTestsWithSquare};

console.log(JSON.stringify(result,null,2));
