'use strict';

const {integerPolynomials}=require('../verify_eight_seven_chords.js');
const {add,sub,mul,prim,gcd,quo,without}=integerPolynomials();
const C=n=>n?[BigInt(n)]:[], T=[0n,1n], one=C(1), two=C(2), four=C(4);
const chi=sub(four,mul(T,T)), sq=p=>mul(p,p);
const scale=(p,n)=>mul(p,C(n));
const key=p=>p.join(',');

// Exact quotient by a primitive common polynomial. Keep numerical content and sign.
function divide(a,b) {
  if (!a.length) return [];
  const out=Array(Math.max(0,a.length-b.length+1)).fill(0n);
  while(a.length>=b.length) {
    const k=a.length-b.length, c=a.at(-1)/b.at(-1);
    if(c*b.at(-1)!==a.at(-1))throw Error('nonintegral division');
    out[k]=c;a=sub(a,[...Array(k).fill(0n),...b.map(v=>v*c)]);
  }
  if(a.length)throw Error('nonexact division');
  return out;
}

function data(chart) {
  let p,old;
  if(chart===0){
    p=[[one,[]],[[],one]];const gs=[two,T];
    for(let j=2;j<=5;j++){
      p.push([0,1].map(i=>sub(mul(T,p[j-1][i]),p[j-2][i])));
      gs.push(sub(mul(T,gs[j-1]),gs[j-2]));
    }
    old=gs.slice(1).map(g=>sub(two,g));
  } else if(chart===4) {
    p=[[one,[]],[C(-1),[]],[[],one],[[],C(-1)],[C(-1),T],[one,scale(T,-1)]];
    old=[four,sub(two,T),add(two,T),chi,mul(T,T)];
  } else throw Error('unknown chart');
  const axes=new Map();
  for(let i=0;i<6;i++)for(let j=0;j<i;j++){
    let v=[sub(p[i][1],p[j][1]),sub(p[j][0],p[i][0])];
    const div=gcd(...v);
    if(div.length>1)v=v.map(x=>divide(x,div));
    let signed=v.flat(), content=signed.reduce((g,x)=>{x=x<0n?-x:x;while(x)[g,x]=[x,g%x];return g},0n);
    if(signed.find(x=>x!==0n)<0n)content=-content;
    v=v.map(x=>x.map(c=>c/content));
    const hkeys=new Map(p.map(([a,b])=>{const h=add(mul(a,v[0]),mul(b,v[1]));return [key(h),h]}));
    axes.set(v.map(key).join('|'),{v,h:[...hkeys.values()]});
  }
  return {chart,p,old,axes:[...axes.values()]};
}

const ap=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])];
const am=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])];
const at=(a,p)=>a.map(v=>mul(v,p));
const ac=p=>[p,[]];
const qmul=(a,b)=>[mul(a[0],b[0]),add(mul(a[1],b[0]),mul(a[0],b[1])),mul(a[1],b[1])];
const qsub=(x,y)=>x.map((v,i)=>sub(v,y[i]));
const qt=(x,p)=>x.map(v=>mul(v,p));
function coordinates(chart,d0,d1,d2) {
  if(chart===4){
    const B=ap(d0,d1);
    return {M:two,B,X:am(d1,d0),Y:am(B,at(d2,two))};
  }
  const M=sub(two,T),B=am(ap(d0,d2),at(d1,T));
  return {M,B,X:am(B,at(d0,M)),Y:am(B,at(d1,M))};
}
function radial({M,B,X,Y}){
  const F=at(am(B,ac(M)),scale(M,4)), D=am(at(Y,two),at(X,T));
  return qsub(qt(qsub([...F,[]],qmul(X,X)),chi),qmul(D,D));
}
function predicted({B,X,Y},p){
  return p.map(([a,b])=>am(am(B,at(X,a)),at(Y,b)));
}
function seed(old,{v,h},hi,oi) {
  const R=old[oi],H=h[hi];
  const U=add(mul(chi,sq(v[0])),sq(sub(scale(v[1],2),mul(T,v[0]))));
  const V=scale(mul(chi,H),-4),W=scale(mul(chi,sub(R,one)),-4);
  const values=[...old.map(ac),...h.filter((_,i)=>i!==hi).map(g=>[R,sub(H,g)])];
  return {U,V,W,R,H,values};
}
function reduce([a,b,c],{U,V,W}) {
  return [sub(mul(U,a),mul(W,c)),sub(mul(U,b),mul(V,c))];
}
function norm([a,b],{U,V,W}) {
  return add(sub(mul(U,sq(a)),mul(V,mul(a,b))),mul(W,sq(b)));
}
module.exports={data,coordinates,radial,predicted,seed,reduce,norm,ap,am,at,ac,C,T,chi,one,two,four,sq,scale,key,divide,add,sub,mul,prim,gcd,quo,without};
