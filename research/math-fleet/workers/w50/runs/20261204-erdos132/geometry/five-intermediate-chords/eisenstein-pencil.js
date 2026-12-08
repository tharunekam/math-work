'use strict';
const {circleField}=require('../verify_eight_seven_chords.js');
const {pg,modp}=require('../six-higher-eight-pin-curve-sieve.js');
function eisensteinPencil(swap=false){
 const F=circleField(3),{zero,one:unit,root,multiply,scale,plus,minus,times,gcd}=F,one=new Map([[0,unit]]);
 const tr=p=>{while(p.length&&!p.at(-1).length)p.pop();return p;},zr=a=>a[0]===0n&&a[1]===0n;
 const sum=(a,b)=>[a[0]+b[0],a[1]+b[1]],m=(a,b,j=0)=>new Map([[swap?256*b+a:256*a+b,root(j)]]);
 function add(...qs){const s=new Map();for(const q of qs)for(const [k,c] of q){const z=sum(s.get(k)||zero,c);if(zr(z))s.delete(k);else s.set(k,z);}return s;}
 const sub=(a,b)=>add(a,new Map([...b].map(([k,c])=>[k,scale(c,-1n)])));
 function mul(a,b){const s=new Map();for(const [i,c] of a)for(const [j,d] of b){const k=i+j,z=sum(s.get(k)||zero,multiply(c,d));if(zr(z))s.delete(k);else s.set(k,z);}return s;}
 const unpack=k=>{const a=Math.round(k/256);return [a,k-256*a];};
 function rect(q){if(!q.size)return [];const v=[...q].map(([k,c])=>[...unpack(k),c]),x=Math.min(...v.map(t=>t[0])),y=Math.min(...v.map(t=>t[1])),n=1+Math.max(...v.map(t=>t[1]))-y,M=Array.from({length:n},()=>[]);for(const [a,b,c] of v){const row=M[b-y];while(row.length<=a-x)row.push(zero);row[a-x]=c;}return M;}
 const p=65521n;let w=2n;while((w*w+w+1n)%p!==0n)w++;
 function residue(M,at=37){const a=BigInt(at),r=M.map(row=>{let n=0n;for(let i=row.length-1;i>=0;i--)n=(a*n+row[i][0]+w*row[i][1])%p;return modp(Number(n));});while(r.length&&!r.at(-1))r.pop();return r;}
 const gcdI=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;};
 function exactUPseudo(A,B,limit){if(!A.length)return [];const lc=B.at(-1)[0];if(!lc||B.at(-1)[1])throw Error('nonrational normalized divisor');let q=[],n=0;
  while(A.length>=B.length){const i=A.length-B.length,c=A.at(-1),shift=Array(i).fill(zero);q=plus(q.map(x=>scale(x,lc)),[...shift,c]);A=minus(A.map(x=>scale(x,lc)),[...shift,...B.map(x=>multiply(x,c))]);n++;}
  if(A.length)throw Error('inexact content quotient');const z=lc**BigInt(limit-n);return q.map(x=>scale(x,z));}
 function primitive(M){M=tr(M.slice());if(!M.length)return [];let content=[];for(const row of M){content=gcd(content,row);if(content.length===1)break;}
  if(content.length>1){const lim=Math.max(...M.map(a=>a.length))-content.length+1;M=M.map(row=>exactUPseudo(row,content,lim));}
  let c=0n;for(const a of M)for(const x of a){c=gcdI(c,x[0]);c=gcdI(c,x[1]);}return c===1n?M:M.map(a=>a.map(x=>[x[0]/c,x[1]/c]));}
 function gcdV(A,B){A=primitive(A);B=primitive(B);if(A.length<B.length)[A,B]=[B,A];
  while(B.length>1){while(A.length>=B.length){const k=A.length-B.length,a=A.at(-1),b=B.at(-1);A=primitive(A.map((t,i)=>minus(times(t,b),i>=k?times(B[i-k],a):[])));}
   [A,B]=[B,A];}
  return B.length?[[unit]]:A;
 }
 function quoV(A,B){let Q=[];while(A.length>=B.length){const k=A.length-B.length,a=A.at(-1),b=B.at(-1);Q=Q.map(t=>times(t,b));while(Q.length<=k)Q.push([]);Q[k]=plus(Q[k],a);A=tr(A.map((t,i)=>minus(times(t,b),i>=k?times(B[i-k],a):[])));}if(A.length)throw Error('inexact bivariate quotient');return primitive(Q);}
 function strip(R,guards,at){R=primitive(R);for(const G of guards){if(!G.length)return [];while(R.length>1){const r=residue(R,at),g=residue(G,at);if((r.length===R.length||g.length===G.length)&&pg(r,g).length===1)break;const d=gcdV(R,G);if(d.length<=1)break;R=quoV(R,d);}}return R;}
 return {one,m,add,sub,mul,rect,unpack,primitive,residue,strip,rootResidue:Number(w)};
}
module.exports={eisensteinPencil};
