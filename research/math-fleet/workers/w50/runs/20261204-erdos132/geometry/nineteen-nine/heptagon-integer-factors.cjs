'use strict';
const abs=a=>a<0n?-a:a;
function gcdInt(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function trim(a){while(a.length&&a.at(-1)===0n)a.pop();return a;}
function primitive(a){if(!a.length)return [];let g=a.reduce(gcdInt,0n);if(a.at(-1)<0n)g=-g;return a.map(x=>x/g);}
function prod(a,b){const r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return trim(r);}
function tryDivide(a,b){a=a.slice();const q=Array(a.length-b.length+1).fill(0n);while(a.length>=b.length){const k=a.length-b.length;if(a.at(-1)%b.at(-1))return null;q[k]=a.at(-1)/b.at(-1);for(let j=0;j<b.length;j++)a[k+j]-=q[k]*b[j];trim(a);}return a.length?null:q;}
function residueArithmetic(p){
 const mod=x=>(x%p+p)%p, R=x=>Number((x%BigInt(p)+BigInt(p))%BigInt(p));
 const inverse=x=>{if(!x)throw Error('singular residue');let a=1;for(let k=p-2;k;k>>=1,x=x*x%p)if(k&1)a=a*x%p;return a;};
 function norm(a){while(a.length&&!a.at(-1))a.pop();return a;}
 const add=(a,b,sign=1)=>norm(Array.from({length:Math.max(a.length,b.length)},(_,j)=>mod((a[j]||0)+sign*(b[j]||0))));
 function mul(a,b){if(!a.length||!b.length)return [];const r=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=mod(r[i+j]+a[i]*b[j]);return norm(r);}
 function divide(a,b){a=a.slice();const q=Array(Math.max(a.length-b.length+1,0)).fill(0),u=inverse(b.at(-1));while(a.length>=b.length){const k=a.length-b.length,h=q[k]=mod(a.at(-1)*u);for(let j=0;j<b.length;j++)a[k+j]=mod(a[k+j]-h*b[j]);norm(a);}return [norm(q),a];}
 const rem=(a,b)=>divide(a,b)[1],monic=a=>a.length?a.map(x=>mod(x*inverse(a.at(-1)))):[];
 function egcd(a,b){let s=[1],t=[];while(b.length){const [q,r]=divide(a,b);[a,b]=[b,r];[s,t]=[t,add(s,mul(q,t),-1)];}const I=inverse(a.at(-1));return [a.map(x=>mod(x*I)),s.map(x=>mod(x*I))];}
 function factors(poly){
  const n=poly.length-1,d=norm(poly.slice(1).map((x,i)=>mod((i+1)*x)));if(egcd(poly,d)[0].length>1)return null;
  let xp=[1];for(let i=0;i<p;i++)xp=rem(mul(xp,[0,1]),poly);
  const M=Array.from({length:n},()=>Array(n).fill(0));let v=[1];
  for(let j=0;j<n;j++){for(let i=0;i<n;i++)M[i][j]=mod((v[i]||0)-(i===j?1:0));v=rem(mul(v,xp),poly);}
  const piv=[];let row=0;
  for(let j=0;j<n;j++){let k=row;while(k<n&&!M[k][j])k++;if(k===n)continue;
   [M[row],M[k]]=[M[k],M[row]];const u=inverse(M[row][j]);M[row]=M[row].map(x=>mod(x*u));
   for(let h=0;h<n;h++)if(h!==row&&M[h][j]){const x=M[h][j];M[h]=M[h].map((v,l)=>mod(v-x*M[row][l]));}
   piv.push(j);row++;
  }
  let out=[poly];
  for(let j=0;j<n;j++)if(!piv.includes(j)){const q=Array(n).fill(0);q[j]=1;piv.forEach((h,i)=>q[h]=mod(-M[i][j]));norm(q);
   for(let x=0;x<p;x++){const pol=add(q,[x],-1),next=[];for(const f of out){const g=egcd(f,pol)[0];if(g.length<=1||g.length===f.length){next.push(f);continue;}next.push(g,monic(divide(f,g)[0]));}out=next;}
   if(out.length===n-piv.length)break;
  }
  if(out.length!==n-piv.length)throw Error('incomplete Berlekamp split');return out;
 }
 return {p,R,add,mul,rem,divide,egcd,factors};
}
function rationalFactors(input){
 const f=primitive(input.map(BigInt)),n=f.length-1;if(n<=1)return [f];const a=f.at(-1);
 const F=f.map((v,i)=>i===n?1n:v*a**BigInt(n-1-i));
 function monicFactors(P){
  const m=P.length-1;if(m<=1)return [P];let best=null;
  for(const p of [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]){
   const K=residueArithmetic(p),parts=K.factors(P.map(K.R));if(!parts)continue;
   if(parts.length===1)return [P];if(!best||parts.length<best.parts.length)best={K,parts};if(parts.length===2)break;
  }if(!best)throw Error('no squarefree prime found; start with a squarefree input');
  const {K,parts}=best,p=BigInt(K.p),H=(1n<<BigInt(m+1))*P.reduce((s,x)=>s+abs(x),0n);
  for(let mask=1;mask<(1<<parts.length)-1;mask++){let U=[1],V=[1];for(let i=0;i<parts.length;i++)if(mask>>i&1)U=K.mul(U,parts[i]);else V=K.mul(V,parts[i]);
   if(U.length-1>m/2)continue;
   let A=U.map(BigInt),B=V.map(BigInt),M=p;const inv=K.egcd(V,U)[1];
   while(M<=H){
    const C=prod(A,B),E=P.map((x,i)=>{const y=x-(C[i]||0n);if(y%M)throw Error('Hensel invariant');return K.R(y/M);});
    while(E.length&&!E.at(-1))E.pop();const S=K.rem(K.mul(E,inv),U),[T,rest]=K.divide(K.add(E,K.mul(S,V),-1),U);
    if(rest.length||S.length>=A.length||T.length>=B.length)throw Error('invalid correction');
    for(let i=0;i<S.length;i++)A[i]+=M*BigInt(S[i]);for(let i=0;i<T.length;i++)B[i]+=M*BigInt(T[i]);M*=p;
   }
   A=A.map(x=>x*2n>M?x-M:x);const Btrue=tryDivide(P,A);
   if(Btrue)return [...monicFactors(A),...monicFactors(Btrue)];
  }return [P];
 }
 const out=monicFactors(F).map(g=>primitive(g.map((z,i)=>z*a**BigInt(i))));
 if(primitive(out.reduce(prod,[1n])).join(',')!==f.join(','))throw Error('incorrect rational factors');return out;
}
module.exports={rationalFactors};
