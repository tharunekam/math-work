"use strict";
function integerPolynomials(){
  const trim=a=>{while(a.length&&a[a.length-1]===0n)a.pop();return a};
  const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
  const sub=(a,b)=>add(a,b.map(x=>-x));
  const shift=(a,n)=>a.length?[...Array(n).fill(0n),...a]:[];
  function mul(a,b){if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0n);
    for(let i=0;i<a.length;i++)if(a[i])for(let j=0;j<b.length;j++)if(b[j])c[i+j]+=a[i]*b[j];
    return trim(c)}
  function igcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
  function prim(a){a=trim(a);if(!a.length)return [];let g=a.reduce(igcd,0n);if(a.at(-1)<0n)g=-g;return g===1n?a:a.map(x=>x/g)}
  function rem(a,b){a=prim(a);b=prim(b);if(!b.length)throw Error("zero divisor");
    while(a.length>=b.length){const ca=a.at(-1),cb=b.at(-1),g=igcd(ca,cb);
      a=prim(sub(a.map(x=>x*(cb/g)),shift(b.map(x=>x*(ca/g)),a.length-b.length)))}return a}
  function gcd(a,b){a=prim(a);b=prim(b);while(b.length)[a,b]=[b,rem(a,b)];return a}
  function quo(a,b){a=prim(a);b=prim(b);if(b.length<=1)return a;let q=[];
    while(a.length>=b.length){const ca=a.at(-1),cb=b.at(-1),k=a.length-b.length;
      q=add(q.map(x=>x*cb),shift([ca],k));
      a=sub(a.map(x=>x*cb),shift(b.map(x=>x*ca),k))}
    if(a.length)throw Error("inexact quotient");return prim(q)}
  function without(a,b){if(!a.length)return [];a=prim(a);
    while(a.length>1){const d=gcd(a,b);if(d.length<=1)break;a=quo(a,d)}return a}
  const cyclo=[];
  function phi(n){if(cyclo[n])return cyclo[n];let a=sub(shift([1n],n),[1n]);
    for(let i=1;i<n;i++)if(n%i===0)a=quo(a,phi(i));return cyclo[n]=a}
  return {add,sub,mul,shift,prim,gcd,quo,without,phi};
}

function eightAxialExtensions(R,k) {
  const {add,sub,mul,shift,prim,gcd,without,phi}=R;
  const mon=d=>shift([1n],d),S=mon(14),trace=d=>add(mon(14+d),mon(14-d));
  const old=Array.from({length:7},(_,i)=>sub(add(S,S),trace(2*i+2)));
  const exponents=[...new Set(Array.from({length:8},(_,i)=>Math.abs(2*i-k)))].sort((a,b)=>a-b);
  const proj=exponents.map(trace);
  let forbidden=mon(1);
  for(let d=1;d<=28;d++)if((d%2?d:d/2)<=14)forbidden=mul(forbidden,phi(d));
  const records=new Set(),seeds=[];
  for(const [a,b] of [[0,1],[0,2],[1,2]])for(let v=0;v<7;v++)for(let w=0;w<7;w++){
    if(v===w)continue;
    const N=sub(old[w],old[v]),D=sub(proj[a],proj[b]);
    const host=sub(N,D);
    if(k%2===0&&!host.length)continue;
    const invalid=mul(forbidden,mul(N,D)),exclude=k%2===0?mul(invalid,host):invalid;
    const clean=p=>without(p,exclude),DD=mul(D,D),ND=mul(N,D),base=mul(S,add(DD,mul(N,N)));
    const rel=proj.map(T=>old.map(O=>sub(sub(base,mul(ND,T)),mul(DD,O))));
    const others=proj.map((_,i)=>i).filter(i=>i!==a&&i!==b);
    for(const omitted of others){
    let candidates=[clean(rel[a][v])];
    for(const i of others){if(i===omitted)continue;
      const ph=rel[i].filter((_,j)=>j!==v&&j!==w);
      if(ph.some(p=>!p.length))continue;
      const keep=new Map();
      for(const p of candidates)if(!p.length||p.length>1)for(const f of ph){
        const q=p.length?gcd(p,f):clean(f);if(q.length>1)keep.set(q.join(','),q)}
      candidates=[...keep.values()];
    }
    for(const P of candidates)if(!P.length||P.length>1){
      if(!P.length)throw Error("generic nonhost progression point");
      records.add(P.join(','));seeds.push([a,b,v,w,omitted,P.join(',')]);
    }
  }
  }
  return {k,records:[...records],seeds};
}

function offaxisProgression(R,which) {
 const {add,sub,mul,shift,prim,gcd,without,phi}=R;
 const m=d=>shift([1n],d),S=m(7),H=Array.from({length:8},(_,i)=>m(7+i)),J=Array.from({length:8},(_,i)=>m(7-i));
 const old=Array.from({length:7},(_,i)=>sub(add(S,S),add(m(8+i),m(6-i))));
 let bad=m(1);for(let d=1;d<=14;d++)bad=mul(bad,phi(d));
 const output=new Set();let total=0,used=0;
 const triple=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]][which], [a,b,c]=triple;
 const T=sub(J[b],J[a]),U=sub(H[b],H[a]),V=sub(J[c],J[a]),W=sub(H[c],H[a]);
 const D=sub(mul(T,W),mul(U,V)),D2=mul(D,D);
 for(let l=0;l<7;l++)for(let s=0;s<7;s++)for(let t=0;t<7;t++){
   if(l===s||l===t||s===t)continue;total++;
   const E=sub(old[l],old[s]),F=sub(old[l],old[t]);
   const X=sub(mul(E,W),mul(U,F)),Y=sub(mul(T,F),mul(V,E));
   const circular=sub(mul(X,Y),D2);
   if(!circular.length)continue;
   const axis=Array.from({length:13},(_,i)=>sub(X,shift(Y,i+1)));
   if(axis.some(P=>!P.length))continue;
   const hosts=H.map((_,i)=>[sub(X,shift(D,i)),sub(shift(Y,i),D)]);
   if(hosts.some(([a,b])=>!a.length&&!b.length))continue;
   const P0=mul(S,add(D2,mul(X,Y)));
   const rel=H.map((A,i)=>old.map(o=>sub(sub(P0,mul(D,add(mul(X,J[i]),mul(Y,A)))),mul(D2,o))));
   const initial=without(rel[a][l],bad);
   if(initial.length===1)continue;used++;
   const other=[0,1,2,3,4,5,6,7].filter(i=>!triple.includes(i));
   const labels=[0,1,2,3,4,5,6].filter(i=>i!==l&&i!==s&&i!==t);
   for(const ignored of other){
     const pins=other.filter(i=>i!==ignored);
     function branch(P,i,left){
       if(P.length===1)return;
       if(i===pins.length){if(!P.length)throw Error("unconstrained nonaxis point "+JSON.stringify([which,l,s,t,ignored]));
         P=without(P,circular);
         for(const A of axis)P=without(P,A);
         for(const [A,B] of hosts)P=without(P,gcd(A,B));
         if(P.length>1)output.add(P.join(','));
         return;
       }
       for(const h of left){const eq=rel[pins[i]][h];
         const next=eq.length?(P.length?gcd(P,eq):without(eq,bad)):P;
         if(next.length!==1)branch(next,i+1,left.filter(x=>x!==h));
       }
     }
     branch(initial,0,labels);
   }
 }
 return {which,total,used,records:[...output]};
}
const ring=integerPolynomials();
for(let k=1;k<=7;k++){
  const r=eightAxialExtensions(ring,k);
  const orders=new Set();
  for(const word of r.records){
    let p=word.split(",").map(BigInt);
    for(const n of [15,17,30,32,34,36]){
      const f=ring.phi(n);
      if(ring.gcd(p,f).length>1){orders.add(n);p=ring.without(p,f)}
    }
    if(p.length>1)throw Error("unclassified axial extension");
  }
  console.log("axis",k,"survivor powers",r.records.length,"cyclotomic orders",Array.from(orders).sort((a,b)=>a-b));
}
for(let i=0;i<4;i++){
  const r=offaxisProgression(ring,i);
  if(r.total!==210||r.records.length)throw Error("nonaxial off-circle extension");
  console.log("anchor triple",i,"seeds",r.total,"nonaxial off-circle factors",r.records.length);
}
