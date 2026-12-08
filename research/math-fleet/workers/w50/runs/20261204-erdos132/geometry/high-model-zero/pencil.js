'use strict';
// Relative to the middle pin u, let Y=w/u and Z=conjugate(w)*u.
// All physical squared spokes at relative phase t equal B-Y/t-Z*t.
function modelZeroPencil(host){
  const m=(a,b,c=1n)=>new Map([[256*a+b,c]]), one=m(0,0), two=m(0,0,2n);
  function add(...terms){const s=new Map();for(const t of terms)for(const [k,c] of t){const n=(s.get(k)||0n)+c;if(n)s.set(k,n);else s.delete(k);}return s;}
  const neg=p=>new Map([...p].map(([k,c])=>[k,-c])),sub=(p,q)=>add(p,neg(q));
  function mul(p,q){const s=new Map();for(const [j,c] of p)for(const [k,d] of q){const h=j+k,n=(s.get(h)||0n)+c*d;if(n)s.set(h,n);else s.delete(h);}return s;}
  const mon=(p,a,b)=>mul(p,m(a,b)),scale=(p,c)=>mul(p,m(0,0,c));
  const T=add(m(1,0),m(-1,0)),E=sub(two,T),L=sub(m(1,0),m(-1,0));
  const M=scale(mul(E,L),2n), relative=host?.relative||[[2,0],[0,1],[1,1]];
  const H=host?.H||[[1,0],[2,0],[3,0],[-2,1],[-1,1],[0,1],[1,1],[2,1]];
  const D=H.map(([a,b,sign=1])=>sub(sub(two,m(a,b,BigInt(sign))),m(-a,-b,BigInt(sign))));
  function build(i,j,k){
    const a=D[i],b=D[j],c=D[k],mid=sub(add(a,c),mul(T,b)),x=sub(add(a,c),scale(b,2n)),d=mul(E,sub(c,a)),lx=mul(L,x);
    const Y=add(lx,d),Z=sub(lx,d),B=scale(mul(L,mid),2n),r=sub(mul(Y,Z),mul(M,sub(B,M))),off=sub(B,scale(M,2n));
    const tests=relative.map(([a,b,sign=1])=>{const s=sub(B,scale(add(mon(Y,-a,-b),mon(Z,a,b)),BigInt(sign)));return D.map(d=>sub(s,mul(M,d)));});
    return {r,off,tests,Y,Z,B,M};
  }
  const unpack=k=>{const a=Math.round(k/256);return [a,k-256*a];};
  function rect(p){if(!p.size)return [];const pts=[...p].map(([k,c])=>[...unpack(k),c]);const minU=Math.min(...pts.map(t=>t[0])),minV=Math.min(...pts.map(t=>t[1])),width=1+Math.max(...pts.map(t=>t[1]))-minV,rows=Array.from({length:width},()=>[]);for(const [u,v,c] of pts){const a=rows[v-minV];while(a.length<=u-minU)a.push(0n);a[u-minU]=c;}return rows;}
  return {build,H,D,rect,unpack,add,sub,mul,mon,m,one};
}
module.exports={modelZeroPencil};
