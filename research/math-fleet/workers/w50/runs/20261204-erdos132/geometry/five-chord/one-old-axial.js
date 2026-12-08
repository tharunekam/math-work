'use strict';
const P=require('./projection.js');
const {data,coordinates,radial,predicted,seed,reduce,norm,am,at,C,T,chi,sq,scale,key,divide,add,sub,mul,prim,gcd,quo,without}=P;

function integerSqrt(n) {
  if(n<0n)return null;
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  while(true){const y=(x+n/x)/2n;if(y>=x)return x*x===n?x:null;x=y}
}
function squareRoot(p) {
  if(!p.length)return [];
  if(p.length%2===0)return null;
  const n=(p.length-1)/2, top=integerSqrt(p.at(-1));if(top===null)return null;
  let a=Array(n+1).fill(0n);a[n]=top;
  for(let i=n-1;i>=0;i--){
    const e=(p[n+i]||0n)-(sq(a)[n+i]||0n),d=2n*top;
    if(e%d)return null;a[i]=e/d;
  }
  return sub(sq(a),p).length?null:a;
}
function branches(S){
  const D=sub(sq(S.V),scale(mul(S.U,S.W),4)),r=squareRoot(D);
  if(r===null)return [{quadratic:true}];
  return (r.length?[r,scale(r,-1)]:[r]).map(v=>{
    let n=sub(v,S.V),d=scale(S.U,2);const g=gcd(n,d);
    n=divide(n,g);d=divide(d,g);
    return {n,d};
  });
}
function convert(E,b,S) {return b.quadratic?norm(E,S):add(mul(E[0],b.d),mul(E[1],b.n))}
function testQuadratic(E,b,S){
  return b.quadratic?norm(reduce(E,S),S):add(add(mul(sq(b.d),E[0]),mul(mul(b.d,b.n),E[1])),mul(sq(b.n),E[2]));
}
function primitiveDerivative(a){return a.slice(1).map((x,i)=>x*BigInt(i+1))}
function squarefree(p){return p.length>1?quo(p,gcd(p,primitiveDerivative(p))):prim(p)}
function lcm(a,b) {if(!a.length||!b.length)return [];return prim(mul(a,quo(b,gcd(a,b))))}
function drop(p,forbidden) {
  p=prim(p);if(p.length===0)return p;
  for(const f of forbidden){if(p.length<=1)break;p=without(p,f)}
  return p;
}
function rowEquations(D,S,b,ds) {
  const c=coordinates(D.chart,...ds),v=predicted(c,D.p.slice(3));
  const R=()=>testQuadratic(radial(c),b,S);
  return {radial:R,pins:v.map(q=>()=>S.values.map(d=>convert(am(q,at(d,c.M)),b,S)))};
}
function banned(D,S,b) {
  const pol=[chi,S.U],old=D.old;
  for(let i=0;i<old.length;i++){
    pol.push(old[i]);for(let j=0;j<i;j++)pol.push(sub(old[i],old[j]));
  }
  if(!b.quadratic) {
    const vals=S.values.map(e=>convert(e,b,S));
    pol.push(b.d,...vals,convert([sub(S.R,C(2)),S.H],b,S));
    for(let i=0;i<vals.length;i++)for(let j=0;j<i;j++)pol.push(sub(vals[i],vals[j]));
  }
  return pol;
}
function restrict(F, alternatives) {
  if(alternatives.some(p=>p.length===0))return F;
  if(!F.length)return alternatives.reduce((a,b)=>lcm(a,b),C(1));
  let remain=F;
  for(const p of alternatives){if(remain.length<=1)break;remain=without(remain,p)}
  return quo(F,remain);
}

function generic(D,S,b){
  if (banned(D,S,b).some(f=>f.length===0))return {impossible:true};
  let supported=[];
  for(let a=0;a<8;a++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){
    const {radial,pins}=rowEquations(D,S,b,[a,j,k].map(i=>S.values[i]));
    if(!pins.every(f=>f().some(z=>!z.length)))continue;
    if(!radial().length)supported.push([a,j,k]);
  }
  return {count:supported.length};
}

function chartRun(chart,onlyAxis,onlyH,onlyO){
  const D=data(chart),rows=[];
  for(const [i,axis] of D.axes.entries()) if(axis.h.length===4&&(onlyAxis===undefined||onlyAxis===i)) {
    for(let h=0;h<4;h++)if(onlyH===undefined||h===onlyH)
      for(let j=0;j<5;j++)if(onlyO===undefined||j===onlyO) {
        const S=seed(D.old,axis,h,j);
        rows.push({axis:i,hue:h,old:j,branches:branches(S).map(b=>({...generic(D,S,b),quadratic:!!b.quadratic}))});
      }
  }
  return {chart,rows};
}
module.exports={integerSqrt,squareRoot,branches,convert,testQuadratic,banned,restrict,squarefree,lcm,drop,rowEquations,generic,chartRun};
if(require.main===module)for(const chart of [0,4])console.log(JSON.stringify(chartRun(chart)));
