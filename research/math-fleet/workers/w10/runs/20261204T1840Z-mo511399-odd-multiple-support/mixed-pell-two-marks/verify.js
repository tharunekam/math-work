"use strict";
const assert=require("node:assert/strict");
function classify(){
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a;}
 const rat=(n,d=1n)=>{if(!d)throw Error("denominator");if(d<0n){d=-d;n=-n;}const g=gcd(n,d);return[n/g,d/g];};
 const add=([a,b],[c,d])=>rat(a*d+b*c,b*d),sub=([a,b],[c,d])=>rat(a*d-b*c,b*d),mul=([a,b],[c,d])=>rat(a*c,b*d),div=([a,b],[c,d])=>rat(a*d,b*c),sq=r=>mul(r,r),isZero=r=>r[0]===0n;
 const T=[rat(0n),rat(-1n,3n),rat(1n,5n),rat(-1n,27n)],par=[[4n,-1n,1n],[1n,0n,1n],[4n,-1n,9n]],cand=new Map;const addC=(p,q)=>{if(p[0]>0n)cand.set(p.join('/')+':'+q.join('/'),[p,q]);};
 for(const [v,b,a]of par)for(let i=0;i<T.length;i++)for(let j=0;j<i;j++){
 const l=add(rat(b),mul(rat(a),T[i])),r=add(rat(b),mul(rat(a),T[j]));if(isZero(l)||isZero(r))continue;
 const x=div(rat(-v),l),y=div(rat(-v),r),p=div(sub(x,y),sub(T[i],T[j]));addC(p,sub(x,mul(p,T[i])));
 }addC(rat(4n),rat(4n));addC(rat(36n),rat(-12n));
 const survivors=[];for(const [p,q]of cand.values()){let mask=0,good=true;
 for(const [v,b,a]of par){const A=mul(rat(a),p),B=add(mul(rat(b),p),mul(rat(a),q)),C=add(rat(v),mul(rat(b),q)),disc=sub(sq(B),mul(rat(4n),mul(A,C)));if(isZero(disc))continue;
 let bits=0,count=0;for(let i=0;i<T.length;i++){const t=T[i];if(isZero(add(C,mul(t,add(B,mul(t,A)))))){bits|=1<<i;count++;}}
 if(count!==2){good=false;break;}mask^=bits;}
 if(good&&(mask&6)===0)survivors.push({p:p.map(String),q:q.map(String),allowedOddRootMask:mask});
 }return{generated:cand.size,survivors};
}
function checks(n=5){let W=26n,z=5n;const out=[];for(let i=0;i<n;i++){const t=z*z,abc=[(t-1n)/4n,t,(9n*t-1n)/4n],x=[3n,36n*t-12n],y=[(3n*t+1n)*W/4n,(3n*t-2n)*(6n*t-1n)*(9n*t-2n)];assert.equal(W*W-27n*t,1n);assert(z%2n===1n);
 for(let j=0;j<2;j++)assert.equal(abc.reduce((s,a)=>s*(1n+a*x[j]),1n),y[j]*y[j]);out.push({z:String(z),W:String(W),abc:abc.map(String),inputs:x.map(String),ordinates:y.map(String)});
 [W,z]=[1351n*W+7020n*z,260n*W+1351n*z];}return out;}
const result={positive:checks(),affine:classify()};assert.deepEqual(result.affine.survivors,[{p:["36","1"],q:["-12","1"],allowedOddRootMask:0}]);if(require.main===module)console.log(JSON.stringify(result,null,2));module.exports={checks,classify};
