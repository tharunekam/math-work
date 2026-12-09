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

function enumeratePentagonExtensions(R,mode,range,spare=1){
  if(spare!==1&&spare!==2)throw Error("expected one or two spare distances");
  const {root,one,plus,minus,times,shift,primitive,gcd,without,constPoly,pack}=R;
  const s=shift([one],2),mono=(k,j)=>shift([root(j)],k);
  const trace=(k,j)=>plus(mono(2+k,j),mono(2-k,-j));
  const old=[trace(0,1),trace(0,2),...[0,1,2,3,4].map(j=>trace(2,j))]
    .map(v=>minus(plus(s,s),v));
  const proj=mode===0?[trace(0,0),trace(0,1),trace(0,2),...[0,1,2,3,4].map(j=>trace(2,j))]:
    [0,1,2,3,4].map(j=>trace(1,j));
  const bad=shift(minus(shift([one],20),[one]),1);
  const verdict=new Map(), generic=[],singular=[];
  let seeds=0;
  const first=spare===1?[[0,1],[0,2],[1,2]]:[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
  for(const [a,b] of first) for(let v=0;v<7;v++) for(let w=0;w<7;w++){
    if(v===w)continue;
    const index=seeds++;
    if(index<range[0]||index>=range[1])continue;
    const N=minus(old[w],old[v]),D=minus(proj[a],proj[b]);
    const host=minus(N,D);
    if(!N.length||!D.length||(!mode&&!host.length))continue;
    const DD=times(D,D),ND=times(N,D),base=times(s,plus(DD,times(N,N)));
    const rel=proj.map(q=>old.map(o=>minus(minus(base,times(q,ND)),times(o,DD))));
    let genericRoot=rel[a][v];
    const invalid=times(bad,times(N,D));
    const exclude=!mode?times(invalid,host):invalid;
    const clean=u=>without(u,exclude);
    genericRoot=clean(genericRoot);
    if(genericRoot.length===1)continue;
    const others=proj.map((_,i)=>i).filter(i=>i!==a&&i!==b);
    const missing=spare===1?others.map(i=>[i]):others.flatMap((u,i)=>others.slice(i+1).map(v=>[u,v]));
    for(const omits of missing){
      const omitted=spare===1?omits[0]:omits;
      const test=others.filter(i=>!omits.includes(i));
      const visit=(P,k)=>{
        if(P.length===1)return;
        if(k===test.length){
          if(!P.length){generic.push([index,a,b,v,w,omitted]);return}
          const key=pack(P);if(!verdict.has(key))verdict.set(key,{p:key,seeds:[]});
          verdict.get(key).seeds.push([index,a,b,v,w,omitted]);return;
        }
        const pol=rel[test[k]].filter((_,i)=>i!==v&&i!==w);
        if(pol.some(f=>!f.length)){visit(P,k+1);return}
        const seen=new Map();
        for(const f of pol){
          const q=P.length?gcd(P,f):clean(f);
          if(q.length>1)seen.set(pack(q),q);
        }
        for(const q of seen.values())visit(q,k+1);
      };
      visit(genericRoot,0);
    }
  }
  return {mode,range,seeds,verdict:[...verdict.values()],generic};
}

module.exports={pentagonPolynomialRing,enumeratePentagonExtensions};
if(require.main===module){
const R=pentagonPolynomialRing();
const expected=new Set();
for(let j=0;j<5;j++){
  const q=[R.root(2*j),R.zero,R.root(j),R.zero,R.one];
  expected.add(R.pack(q));
}
for(const mode of [0,1]){
  const r=enumeratePentagonExtensions(R,mode,[0,126]);
  if(r.seeds!==126||r.generic.length)throw Error("ungraded generic extension");
  const actual=new Set(r.verdict.map(x=>x.p));
  if(mode===0&&actual.size)throw Error("off-host point on a single-pentagon axis");
  if(mode===1&&(actual.size!==5||[...actual].some(x=>!expected.has(x))))
    throw Error("unrecognized two-pentagon extension");
  console.log("axis",mode,"seeds",r.seeds,"remaining polynomial factors",actual.size);
  for(const p of actual)console.log(p);
}

}
