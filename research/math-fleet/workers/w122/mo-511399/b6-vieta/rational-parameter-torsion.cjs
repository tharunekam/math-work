'use strict';
// Coefficients are integral and listed from constant term upwards.
function trim(p){while(p.length&&!p.at(-1))p.pop();return p}
function plus(a,b){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)))}
function neg(a){return a.map(x=>-x)}
function minus(a,b){return plus(a,neg(b))}
function mul(a,b){if(!a.length||!b.length)return [];const p=Array(a.length+b.length-1).fill(0n);for(const [i,x] of a.entries())for(const [j,y] of b.entries())p[i+j]+=x*y;return trim(p)}
function scale(k,p){return trim(p.map(x=>k*x))}
function pow(a,n){let p=[1n];for(let i=0;i<n;i++)p=mul(p,a);return p}
function sum(...args){return args.reduce(plus,[])}
function divexact(a,b,required=true){a=a.slice();const q=Array(Math.max(0,a.length-b.length+1)).fill(0n);while(a.length>=b.length){const i=a.length-b.length,c=a.at(-1),d=b.at(-1);if(c%d){if(required)throw Error('Nonintegral coefficient');return null}q[i]=c/d;for(let j=0;j<b.length;j++)a[i+j]-=q[i]*b[j];trim(a)}if(a.length){if(required)throw Error('Remainder');return null}return trim(q)}
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a}
function primitive(p){const g=p.reduce(gcd,0n)*(p.at(-1)<0n?-1n:1n);return {content:g,polynomial:p.map(c=>c/g)}}
const B=[0n,1n],s=pow(B,2),x=minus(s,[1n]),y=mul(B,minus(s,[4n])),alpha=[-3n,0n,-6n],beta=[-2n,0n,10n,0n,1n];
const D=[[],[1n],scale(2n,y),
 sum(scale(3n,pow(x,4)),scale(6n,mul(alpha,pow(x,2))),scale(12n,mul(beta,x)),neg(pow(alpha,2))),
 scale(4n,mul(y,sum(pow(x,6),scale(5n,mul(alpha,pow(x,4))),scale(20n,mul(beta,pow(x,3))),
 scale(-5n,mul(pow(alpha,2),pow(x,2))),scale(-4n,mul(mul(alpha,beta),x)),scale(-8n,pow(beta,2)),neg(pow(alpha,3)))) )];
for(let k=5;k<=12;k++){
 const n=Math.floor(k/2);
 if(k%2)D[k]=minus(mul(D[n+2],pow(D[n],3)),mul(D[n-1],pow(D[n+1],3)));
 else D[k]=divexact(mul(D[n],minus(mul(D[n+2],pow(D[n-1],2)),mul(D[n-2],pow(D[n+1],2)))),D[2]);
}
function reduced(k){let p=D[k],bm=0,dm=0;while(!p[0]){p=p.slice(1);bm++}const q=minus(s,[4n]);for(;;){const next=divexact(p,q,false);if(!next)break;p=next;dm++}const pr=primitive(p);return {order:k,B_factors:bm,B2_minus4_factors:dm,content:String(pr.content),residual:pr.polynomial.map(String)}}

function divisors(n){if(n<0n)n=-n;const a=[];for(let k=1n;k*k<=n;k++)if(n%k===0n){a.push(k);if(k*k!==n)a.push(n/k)}return a}
function positiveRoots(row){const p=row.residual.map(BigInt);if(p.length<2)return {order:row.order,tested:0,roots:[]};let tested=0;const roots=[];for(const a of divisors(p[0]))for(const b of divisors(p.at(-1))){if(gcd(a,b)!==1n)continue;tested++;let z=p.at(-1),d=1n;for(let i=p.length-2;i>=0;i--){d*=b;z=z*a+p[i]*d}if(!z)roots.push(b===1n?String(a):a+'/'+b)}return {order:row.order,tested,roots};}

function groupOrder(numerator,denominator) {
  function rat(a,b=1n){
    if(!b) throw Error('Zero denominator');
    const d=gcd(a,b)*(b<0n?-1n:1n);
    return [a/d,b/d];
  }
  const add=(x,y)=>rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
  const sub=(x,y)=>add(x,[-y[0],y[1]]);
  const times=(x,y)=>rat(x[0]*y[0],x[1]*y[1]);
  const quotient=(x,y)=>rat(x[0]*y[1],x[1]*y[0]);
  const equal=(x,y)=>x[0]===y[0]&&x[1]===y[1];
  const B=rat(BigInt(numerator),BigInt(denominator)),s=times(B,B);
  const A=times(rat(-3n),add(times(rat(2n),s),rat(1n)));
  const beta=add(add(times(s,s),times(rat(10n),s)),rat(-2n));
  const P=[sub(s,rat(1n)),times(B,sub(s,rat(4n)))];
  function onCurve([x,y]){
    return equal(times(y,y),add(add(times(times(x,x),x),times(A,x)),beta));
  }
  if(!onCurve(P)) throw Error('Bad source point');
  let point=P;
  for(let k=2;k<=12;k++){
    const [x,y]=point,[u,v]=P;
    let slope;
    if(equal(x,u)){
      if(!add(y,v)[0]) return k;
      slope=quotient(add(times(rat(3n),times(x,x)),A),times(rat(2n),y));
    }else slope=quotient(sub(v,y),sub(u,x));
    const xx=sub(sub(times(slope,slope),x),u);
    point=[xx,sub(times(slope,sub(x,xx)),y)];
    if(!onCurve(point))throw Error('Group-law check failed');
  }
  return null;
}

function verify(){
  const indices=[1,2,3,4,5,6,7,8,9,10,12];
  const polynomials=indices.map(reduced);
  const roots=polynomials.map(positiveRoots);
  const positive=roots.flatMap(row=>row.roots.map(b=>[b,row.order]));
  if(JSON.stringify(positive)!==JSON.stringify([['6',9],['18',12]]))throw Error('Unexpected root set');
  const controls=[];
  for(const [a,b] of [[-18,1],[-6,1],[6,1],[18,1],[1,2],[-1,2],[1,1],[3,1],[4,1],[5,1],[7,1],[21,1]]){
    const order=groupOrder(a,b);
    const want=b===1&&Math.abs(a)===6?9:b===1&&Math.abs(a)===18?12:null;
    if(order!==want)throw Error('Independent group order mismatch');
    controls.push({numerator:a,denominator:b,order_through_12:order});
  }
  return {polynomials,root_tests:roots,total_tests:roots.reduce((n,row)=>n+row.tested,0),controls};
}
module.exports={verify};
if(require.main===module){
  const result=verify();
  require('node:assert/strict').deepEqual(result,require('./rational-parameter-torsion.json'));
  console.log('Verified '+result.total_tests+' reduced rational-root candidates and '+result.controls.length+' group controls.');
}
