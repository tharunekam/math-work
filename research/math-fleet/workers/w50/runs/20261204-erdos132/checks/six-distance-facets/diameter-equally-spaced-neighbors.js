'use strict';
function diameterArc(q){
 const trim=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a};
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
 const sc=(a,k)=>trim(a.map(x=>x*BigInt(k))),sub=(a,b)=>add(a,sc(b,-1)),mul=(a,b)=>{const z=Array(a.length+b.length).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];return trim(z)};
 const gd=(a,b)=>b?gd(b,a%b):a<0n?-a:a, prim=a=>{if(!a.length)return [];let d=a.reduce(gd,0n);if(a.at(-1)<0n)d=-d;return a.map(x=>x/d);}, key=a=>a.join(','), same=(a,b)=>key(a)===key(b);
 const gcd=(a,b)=>{a=prim(a);b=prim(b);while(b.length){while(a.length>=b.length){const h=a.length-b.length,c=a.at(-1);a=prim(sub(sc(a,b.at(-1)),Array(h).fill(0n).concat(sc(b,c))));}[a,b]=[b,a];}return a;};
 const quo=(a,b)=>{if(!b.length)throw Error('zero divisor');const z=Array(Math.max(0,a.length-b.length+1)).fill(0n);while(a.length>=b.length){const h=a.length-b.length,c=a.at(-1)/b.at(-1);if(c*b.at(-1)!==a.at(-1))throw Error('nonintegral quotient');z[h]=c;a=sub(a,Array(h).fill(0n).concat(sc(b,c)));}if(a.length)throw Error('inexact quotient');return prim(z);};
 const sf=a=>a.length<=1?a:quo(prim(a),gcd(a,a.slice(1).map((v,i)=>v*BigInt(i+1))));
 const unique=v=>[...new Map(v.filter(a=>a.length>1).map(a=>[key(a),a])).values()];
 function restrict(L,eqs){if(eqs.some(a=>!a.length))return L;const eq=unique(eqs.map(sf));if(L===null)return eq;return unique(L.flatMap(f=>eq.map(g=>gcd(f,g))));}
 function exclude(L,bad){if(!bad.length)return [];if(L===null)return null;return unique(L.map(f=>quo(f,gcd(f,bad))));}

 const one=[1n],x=[0n,1n],A=[one,x],U=[[],one],s2=[1n,0n,-1n];
 for(let j=2;j<q;j++){A.push(sub(sc(mul(x,A[j-1]),2),A[j-2]));U.push(sub(sc(mul(x,U[j-1]),2),U[j-2]));}
 const K=[one,...A.slice(1).map(f=>sc(sub(one,f),2))],bad=[s2,...K];
 for(let i=0;i<q;i++)for(let j=0;j<i;j++)bad.push(sub(K[i],K[j]));
 const bound=BigInt((q-1)**2),lo=[bound-1n,bound],den=[bound,bound];
 function possible(f){
   let t=[],w=one;for(let i=f.length-1;i>=0;i--){t=add(mul(t,lo),sc(w,f[i]));w=mul(w,den);}
   return t.some(x=>x<0n)&&t.some(x=>x>0n);
 }
 const rows=[];
 for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++){
  const X=add(sub(K[a],K[b]),one),Y=sub(add(sub(K[a],K[c]),one),mul(X,x));
  const norm=add(mul(s2,sub(mul(X,X),sc(K[a],4))),mul(Y,Y));let L=restrict(null,[norm]);
  for(let j=2;j<q&&(!L||L.length);j++){const spoke=sub(sub(add(K[a],one),mul(X,A[j])),mul(Y,U[j]));L=restrict(L,K.map(t=>sub(spoke,t)));}
  for(const p of bad){if(L&&!L.length)break;L=exclude(L,p);}
  if(L)L=L.filter(possible);if(L===null||L.length)rows.push({a,b,c,X,Y,L});
 }
 const parts=[];
 for(const r of rows)for(let f of (r.L||[])){for(let j=0;j<parts.length&&f.length>1;j++){const h=parts[j],d=gcd(f,h);if(d.length<=1)continue;f=quo(f,d);if(!same(d,h)){parts[j]=d;parts.push(quo(h,d));}}if(f.length>1)parts.push(f);}
 const generic=rows.filter(r=>r.L===null).length;
 const cases=parts.filter(possible).map(p=>({p:p.map(String),triples:rows.filter(r=>r.L===null||r.L.some(f=>same(gcd(f,p),p))).map(r=>[r.a,r.b,r.c])}));
 return {q,rows:rows.length,generic,max:Math.max(generic,...cases.map(r=>r.triples.length)),cases};
}

const results=[4,5,6,7,8].map(diameterArc);
if(results.some(x=>x.generic!==0||x.max!==2))throw Error('unexpected extension count');
console.log(JSON.stringify(results,null,2));
