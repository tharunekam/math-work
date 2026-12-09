'use strict';
const P=require('./polynomial.js');
const {add,sub,scale,mul,square,trim,gcd,gcdInt,one,S}=P;
const {exactRoot}=require('./observer-projection.js');
const {normTuple}=require('./generic-extensions.js');
// All original lengths below use the common similarity denominator L[0].
// The parameter u is a linear combination of the two nonlinear length variables.
function lengths(i){
 const poly=(a,b=0,c=0)=>trim([BigInt(a),BigInt(b),BigInt(c)]);
 let p,q,D;
 if(i===137){D=poly(343,-336,84);p=poly(49,0,12);q=poly(0,0,48);
  return [scale(D,4),add(sub(scale(p,5),scale(q,2)),D),scale(add(p,D),2),add(sub(scale(q,2),scale(p,3)),D),scale(p,4),scale(q,4)];}
 if(i===368){D=one;q=poly(1,-2,1);p=add(q,S);
  return [D,sub(sub(scale(p,2),q),D),sub(scale(p,3),scale(q,2)),sub(scale(p,4),scale(q,3)),p,q];}
 if(i===788){D=poly(48);q=poly(16,-8,1);p=add(scale(S,48),scale(q,3));
  return [scale(D,4),add(scale(sub(p,q),2),scale(D,4)),add(scale(sub(p,q),2),scale(D,8)),add(p,q),scale(p,4),scale(q,4)];}
 if(i===858){D=poly(9);q=poly(3,-9,27);p=add(scale(S,9),poly(1,-3,9));
  return [scale(D,3),add(sub(scale(q,2),scale(p,3)),D),scale(p,3),add(q,scale(D,2)),sub(scale(q,4),D),scale(q,3)];}
 if(i===913){D=poly(36);q=poly(84,-90,27);p=add(scale(S,36),poly(28,-30,9));
  return [scale(D,6),add(scale(sub(q,p),3),scale(D,6)),add(scale(q,2),scale(D,4)),sub(add(scale(p,3),q),scale(D,4)),scale(p,6),scale(q,6)];}
 if(i===1134){D=poly(3);q=poly(3,-6,3);p=add(scale(S,3),poly(1,-2,1));
  return [scale(D,3),add(q,scale(D,3)),q,add(sub(scale(q,2),scale(p,3)),scale(D,6)),scale(p,3),scale(q,3)];}
 if(i===1156){D=poly(3);q=poly(3,-3,1);p=add(scale(S,3),q);
  return [D,sub(scale(p,2),q),sub(p,D),p,q,scale(D,3)];}
 if(i===1235){D=poly(12);q=poly(3,-18,27);p=add(scale(S,12),poly(4,-24,36));
  return [scale(D,2),add(sub(scale(q,2),p),D),scale(sub(p,q),2),scale(add(sub(p,q),D),2),scale(p,2),scale(q,2)];}
 if(i===1263){D=poly(12);q=poly(28,-2,1);p=add(scale(S,12),q);
  return [scale(D,2),sub(add(p,q),scale(D,4)),sub(add(p,q),scale(D,2)),sub(scale(q,2),scale(D,4)),scale(p,2),scale(q,2)];}
 throw Error('unknown conic '+i);
}
function exactDivide(a,b){
 let q=Array(Math.max(0,a.length-b.length+1)).fill(0n);
 while(a.length>=b.length){const h=a.length-b.length,t=a.at(-1)/b.at(-1);
  if(t*b.at(-1)!==a.at(-1))throw Error('nonintegral division');q[h]=t;a=sub(a,[...Array(h).fill(0n),...scale(b,t)]);}
 if(a.length)throw Error('inexact division');return trim(q);
}
function chart(id,word){
 let L=lengths(id);const coeff=L.flat().reduce(gcdInt,0n);L=L.map(a=>a.map(x=>x/coeff));
 const d=Array.from({length:8},()=>Array(8).fill(null));for(let i=0;i<8;i++)d[i][i]=[];
 let h=0;for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)d[i][j]=d[j][i]=L[word[h++]];
 const candidates=[];
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)if(i!==j)for(let k=0;k<8;k++)if(k!==i&&k!==j){
  const a=d[i][j],b=d[i][k],C=sub(add(a,b),d[j][k]),T=sub(scale(mul(a,b),4),square(C));
  if(!T.length||T.at(-1)<0n)continue;
  const content=T.reduce(gcdInt,0n),R=exactRoot(T.map(z=>z/content));if(!R)continue;
  let f=content,s=1n;for(let y=2n;y*y<=f;y++)while(f%(y*y)===0n){s*=y;f/=y*y;}
  const H=scale(R,s);let xs=[],ys=[];
  for(let n=0;n<8;n++){
   const x=sub(add(a,d[i][n]),d[j][n]),z=sub(scale(mul(a,sub(add(b,d[i][n]),d[k][n])),2),mul(C,x));
   xs.push(mul(H,x));ys.push(z);
  }
  const G=[...xs,...ys].reduce(gcd,[]);xs=xs.map(x=>exactDivide(x,G));ys=ys.map(x=>exactDivide(x,G));
  const v=[...xs,...ys].flat().reduce(gcdInt,0n);xs=xs.map(x=>x.map(t=>t/v));ys=ys.map(x=>x.map(t=>t/v));
  const pins=xs.map((x,n)=>[x,ys[n]]),score=Math.max(...[...xs,...ys].map(x=>x.length))*10000+Math.max(...[...xs,...ys].flat().map(z=>Number(z<0n?-z:z)))+Number(f);
  if(!candidates.length||candidates[0].score>score){const old=[],form=[f,0n,1n];let h=0;
   for(let s=0;s<8;s++)for(let t=s+1;t<8;t++){
    const q=add(scale(square(sub(xs[s],xs[t])),f),square(sub(ys[s],ys[t]))),v=word[h++];
    if(old[v]&&old[v].join(',')!==q.join(','))throw Error('length class mismatch in '+id);old[v]=q;
   }
   for(let u=1;u<old.length;u++)if(mul(old[0],L[u]).join(',')!==mul(old[u],L[0]).join(','))throw Error('wrong length ratio in '+id);
   candidates[0]={score,pins,old,form,base:[i,j,k],basisFactor:T,original:L,images:(x,y,h)=>[[x,y,h]]};
  }
 }if(!candidates.length)throw Error('no rational Euclidean chart for '+id);return candidates[0];
}
module.exports={lengths,chart,exactDivide};
