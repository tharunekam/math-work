"use strict";

function pentagonPolynomialRing() {
  const zero = [0n,0n,0n,0n], one = [1n,0n,0n,0n];
  const equal = (a,b) => a.every((x,i)=>x===b[i]);
  const add = (a,b) => a.map((x,i)=>x+b[i]);
  const neg = a => a.map(x=>-x);
  const scale = (a,c) => a.map(x=>x*c);
  function multiply(a,b) {
    const c=Array(7).fill(0n);
    for(let i=0;i<4;i++) for(let j=0;j<4;j++) c[i+j]+=a[i]*b[j];
    for(let k=6;k>=4;k--) for(let d=1;d<=4;d++) c[k-d]-=c[k];
    return c.slice(0,4);
  }
  const powers=[one,[0n,1n,0n,0n],[0n,0n,1n,0n],[0n,0n,0n,1n],[-1n,-1n,-1n,-1n]];
  const root = n => powers[(n%5+5)%5];
  const conjugate = (a,j) => a.reduce((v,x,i)=>add(v,scale(root(i*j),x)),zero);
  const rationalizer = a => [2,3,4].reduce((b,j)=>multiply(b,conjugate(a,j)),one);
  function gcdInt(a,b) {
    a=a<0n?-a:a; b=b<0n?-b:b;
    while(b) [a,b]=[b,a%b];
    return a;
  }
  const trim = a => {while(a.length&&equal(a[a.length-1],zero))a.pop();return a};
  const plus=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||zero,b[i]||zero)));
  const minus=(a,b)=>plus(a,b.map(neg));
  function times(a,b) {
    if(!a.length||!b.length)return [];
    const c=Array(a.length+b.length-1).fill(zero);
    for(let i=0;i<a.length;i++) for(let j=0;j<b.length;j++) c[i+j]=add(c[i+j],multiply(a[i],b[j]));
    return trim(c);
  }
  const shift=(a,n)=>a.length?[...Array(n).fill(zero),...a]:[];
  function primitive(a) {
    a=trim(a);
    if(!a.length)return [];
    const lead=a[a.length-1];
    if(lead.slice(1).some(x=>x!==0n)){
      const b=rationalizer(lead);
      a=a.map(x=>multiply(x,b));
    }
    let g=a.flat().reduce(gcdInt,0n);
    if(a[a.length-1][0]<0n)g=-g;
    return g===1n?a:a.map(c=>c.map(x=>x/g));
  }
  function rem(a,b) {
    if(!b.length)throw Error("division by zero polynomial");
    a=primitive(a); b=primitive(b);
    while(a.length>=b.length){
      const ca=a[a.length-1][0],cb=b[b.length-1][0];
      a=primitive(minus(a.map(x=>scale(x,cb)),shift(b.map(x=>scale(x,ca)),a.length-b.length)));
    }
    return a;
  }
  function gcd(a,b){
    a=primitive(a); b=primitive(b);
    if(a.length<b.length)[a,b]=[b,a];
    while(b.length) [a,b]=[b,rem(a,b)];
    return a;
  }
  function quo(a,b) {
    a=primitive(a);b=primitive(b);
    if(b.length<=1)return a;
    let q=[];
    while(a.length>=b.length){
      const ca=a[a.length-1],cb=b[b.length-1][0],k=a.length-b.length;
      q=plus(q.map(x=>scale(x,cb)),shift([ca],k));
      a=minus(a.map(x=>scale(x,cb)),shift(b.map(x=>multiply(x,ca)),k));
    }
    if(a.length)throw Error("inexact polynomial quotient");
    return primitive(q);
  }
  function without(a,b){
    if(!a.length)return [];
    a=primitive(a);
    while(a.length>1){const c=gcd(a,b);if(c.length<=1)break;a=quo(a,c)}
    return a;
  }
  const constPoly = n => [scale(one,BigInt(n))];
  const pack = a=>a.map(x=>x.map(String).join(",")).join(";");
  return {zero,one,root,scale,multiply,plus,minus,times,shift,primitive,gcd,quo,without,constPoly,pack};
}


function staggeredPentagons(){
 const R=pentagonPolynomialRing();
 const {one,root,plus,minus,times,shift,gcd,without,constPoly,pack}=R;
 const C=constPoly,add=(...p)=>p.reduce(plus,[]),mul=(...p)=>p.reduce(times,C(1));
 const tr=j=>plus([root(j)],[root(-j)]),P=tr(1),Q=tr(2),L=minus(C(2),P),M=minus(C(2),Q),S=shift([one],1),SS=times(S,S);
 const traces=[C(2),P,Q,Q,P],sines=[[],C(1),P,minus([],P),C(-1)];
 const old=[L,M,mul(SS,L),mul(SS,M),...[C(2),P,Q].map(a=>add(C(1),SS,times(S,a)))];
 const collisions=[S,minus(S,C(1))];for(let i=0;i<7;i++)for(let j=0;j<i;j++)collisions.push(minus(old[i],old[j]));
 const distinct=f=>{for(const c of collisions){if(f.length===1)break;f=without(f,c);}return f;};
 const words=[],generic=[];let tests=0;
 for(let i=0;i<7;i++)for(let j=0;j<7;j++)for(let k=0;k<=j;k++){
   tests++;const [a,b,c]=[old[i],old[j],old[k]];
   const A=minus(plus(b,c),times(C(2),a)),B=minus(b,c);
   const T=plus(times(L,minus(a,C(1))),A);
   let h=distinct(minus(mul(C(4),T,L,M),add(mul(M,A,A),mul(L,L,B,B))));
   const rel=[];
   for(const [radius,offset,points] of [[C(1),C(1),[2,3]],[minus([],S),SS,[0,1,2,3,4]]]){
     for(const z of points){
       const dot=minus(times(traces[z],A),mul(L,sines[z],B));
       const numer=minus(mul(C(2),plus(T,times(L,offset))),times(radius,dot));
       rel.push(old.map(d=>minus(numer,mul(C(2),L,d))));
     }
   }
   for(const group of rel){if(h.length===1)break;
     if(group.some(f=>!f.length))continue;
     const condition=group.reduce(times,C(1));h=distinct(gcd(h,condition));
   }
   if(h.length===1)continue;
   if(!h.length)generic.push([i,j,k]);else words.push([i,j,k,pack(h)]);
 }
 return {tests,generic,words};
}
module.exports={staggeredPentagons};
if(require.main===module)console.log(JSON.stringify(staggeredPentagons()));
