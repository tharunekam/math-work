'use strict';

function model(n,preferred,signed=false) {
  const mod=x=>(x%n+n)%n;
  const encode=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
  const key=m=>signed?encode(...m):Math.min(encode(...m),encode(...m.map(x=>mod(-x))));
  function next(m,a) {
    const [x,y,z,w]=m;
    return a==='s'?[mod(-y),x,mod(-w),z]:a==='a'?[y,mod(-x),w,mod(-z)]:[x,mod(y+(a==='p'?x:-x)),z,mod(w+(a==='p'?z:-z))];
  }
  const id=[1,0,0,1],queue=[{m:id,w:''}],seen=new Map([[key(id),'']]);
  const alphabet=signed?['s','a','p','m']:preferred==='p'?['s','p','m']:['s','m','p'];
  for(let k=0;k<queue.length;k++) {
    const {m,w}=queue[k];
    for(const a of alphabet) {
      const v=next(m,a),i=key(v);if(seen.has(i))continue;
      seen.set(i,w+a);queue.push({m:v,w:w+a});
    }
  }
  function word(w) {let m=id;for(const a of w)m=next(m,a);return key(m);}
  return {word,queue,seen,key};
}

// Exact arithmetic in Z[q], q^2=1-q, with common rational scalings.
const plus=([a,b],[c,d])=>[a+c,b+d];
const minus=([a,b],[c,d])=>[a-c,b-d];
const mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c-b*d];
const scale=(z,n)=>[z[0]*n,z[1]*n];
const eq=(x,y)=>x[0]===y[0]&&x[1]===y[1];
function sign([a,b]){
  const s=2n*a-b;
  if(!b)return Math.sign(Number(s>0n)-Number(s<0n));
  if(!s||s>0n===b>0n)return b>0n?1:-1;
  const v=s*s-5n*b*b;
  return (s>0n?1:-1)*(v>0n?1:v<0n?-1:0);
}
function words(k){let v=[''];for(let i=0;i<k;i++)v=v.flatMap(s=>s.endsWith('1')?[s+'0']:[s+'0',s+'1']);return v;}
const h=x=>x==='0'?[1n,1n]:[1n,0n];
const matmul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
const S=[0,-1,1,0],Si=[0,1,-1,0],T=e=>[1,e,0,1],I=T(0);
function matrix(bits,e,sign) {
  const count=bits.filter(x=>x==='1').length;
  if(!count)return sign===1?T(e*(bits.length+1)):matmul(Si,T(e*bits.length));
  let g=T(e),first=true;
  for(const ch of bits) {
    if(ch==='1') {g=matmul(g,first&&sign===-1?Si:S);first=false;e=-e;}
    else g=matmul(g,T(e));
  }
  return g;
}


function directShares(k,small){
 const F=[0n,1n];while(F.length<k+5)F.push(F.at(-1)+F.at(-2));
 const n=F[k+2],m=F[k+3],q=[0n,1n],one=[1n,0n],zero=[0n,0n];
 if(k<=4){const row=small[k-1][1],E=words(k+1),M=new Map(E.map((w,i)=>[w,[BigInt(row.allocations[i]),0n]]));return {n,m,units:BigInt(row.den),get:w=>M.get(w)};}
 const units=100n*n,hInv=x=>x==='0'?q:one,L=(x,j)=>x==='0'?F[j+2]:F[j+1];
 const powers=[one];for(let j=0;j<k;j++)powers.push(mul(powers[j],q));
 const memo=new Map();
 function get(w){if(memo.has(w))return memo.get(w);const f=w[0];
   let s=scale(h(f),35n*n);
   for(let j=0;j<k;j++)s=plus(s,scale(mul(powers[j],hInv(w[k-1-j])),100n*(m*L(f,j)-n*L(f,j+1))));
   let tail=zero;for(const a of ['0','1'])if(f!=='1'||a!=='1')tail=plus(tail,scale(hInv(a),m*L(a,k-1)-n*L(a,k)));
   s=plus(s,scale(mul(mul(tail,powers[k]),[3n,1n]),20n));
   const v=mul(mul(q,h(w[k])),s);memo.set(w,v);return v;
 }
 return {n,m,units,get};
}

module.exports={model,plus,minus,mul,scale,eq,sign,words,h,matmul,S,Si,T,I,matrix,directShares};
