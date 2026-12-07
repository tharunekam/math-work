"use strict";

const D=721n, E=35929n, F=E-D, N=D*E*F, bCurve=-432n*N*N;
const M0=[342n,5208n,N];
const sourceM=[342n,618n,5208n,9150n,11742n,12696n,15000n,15246n];
const basisIndices=[0,2,1,4,5,6];
const mod=(a,m)=>(a%m+m)%m;
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function iroot(x,k){
  if(x<0n)throw Error("negative root");
  if(x<2n)return x;
  const K=BigInt(k);
  let r=1n<<BigInt(Math.ceil(x.toString(2).length/k));
  while(true){const t=((K-1n)*r+x/(r**(K-1n)))/K;if(t>=r)return r;r=t;}
}
function frac(n,d=1n){if(d===0n)throw Error("zero denominator");const c=gcd(n,d)*(d<0n?-1n:1n);return [n/c,d/c];}
const fadd=(p,q)=>frac(p[0]*q[1]+p[1]*q[0],p[1]*q[1]);
const fsub=(p,q)=>frac(p[0]*q[1]-p[1]*q[0],p[1]*q[1]);
const fmul=(p,q)=>frac(p[0]*q[0],p[1]*q[1]);
const fdiv=(p,q)=>frac(p[0]*q[1],p[1]*q[0]);
const fcube=p=>[p[0]**3n,p[1]**3n];
const ftext=p=>p[1]===1n?String(p[0]):String(p[0])+"/"+String(p[1]);
function rationalCube(q){
  const n=q[0]<0n?-q[0]:q[0],u=iroot(n,3),v=iroot(q[1],3);
  return u**3n===n&&v**3n===q[1]?[q[0]<0n?-u:u,v]:null;
}
function power(a,n,p){let r=1;for(a=mod(a,p);n;n=Math.floor(n/2),a=a*a%p)if(n%2)r=r*a%p;return r;}
function fmod(q,p){const P=BigInt(p),d=Number(q[1]%P);if(!d)throw Error("rational pole");return Number(q[0]%P)*power(d,p-2,p)%p;}
const points=sourceM.map(m=>{
  const delta=3n*m*(4n*N-m**3n), w=iroot(delta,2);
  if(w*w!==delta)throw Error("invalid M");
  const U=frac(12n*N,m),V=frac(12n*N*w,m*m);
  if(fsub(fmul(V,V),fcube(U))[0]!==bCurve||fsub(fmul(V,V),fcube(U))[1]!==1n)throw Error("invalid generator");
  return [U,V];
});
function exactAdd(P,Q){
  if(P===null)return Q;if(Q===null)return P;
  const [x,y]=P,[u,v]=Q;
  const dx=fsub(u,x);let slope;
  if(dx[0]===0n){
    if(fadd(y,v)[0]===0n)return null;
    slope=fdiv(fmul(frac(3n),fmul(x,x)),fmul(frac(2n),y));
  }else slope=fdiv(fsub(v,y),dx);
  const x3=fsub(fsub(fmul(slope,slope),x),u);
  return [x3,fsub(fmul(slope,fsub(x,x3)),y)];
}
const exactNeg=P=>P===null?null:[P[0],[-P[1][0],P[1][1]]];
function exactMul(k,P){
  if(k<0)return exactMul(-k,exactNeg(P));
  let R=null;
  while(k){if(k%2)R=exactAdd(R,P);k=Math.floor(k/2);if(k)P=exactAdd(P,P);}
  return R;
}
function crosswalk(oldText,B){
 const k=N/216n,c=frac(6n,35929n),b=frac(-432n*k*k),c2=fmul(c,c),c3=fmul(c2,c);
 const parse=t=>{let [u,v]=t.split("/").map(BigInt);return frac(u,v||1n);};
 const old=oldText.trim().split("\n").map(row=>row.split(/\s+/).map(parse));
 const basis=[old[0],...old.slice(4,9)],tors=old[9];
 function isogeny(P){const x=fdiv(P[0],frac(36n)),y=fdiv(P[1],frac(216n)),x2=fmul(x,x),x3=fmul(x2,x);
  return [fmul(c2,fdiv(fadd(x3,fmul(frac(4n),b)),fmul(frac(9n),x2))),fmul(c3,fdiv(fmul(y,fsub(x3,fmul(frac(8n),b))),fmul(frac(27n),x3)))];
 }
 const target=basisIndices.map(i=>isogeny(points[i]));const key=P=>P===null?"O":P.map(ftext).join(",");
 const primes=[1013,1019];const fs=primes.map(p=>{
  const mod=x=>(x%p+p)%p,inv=new Int32Array(p);inv[1]=1;for(let i=2;i<p;i++)inv[i]=p-Math.floor(p/i)*inv[p%i]%p;
  const red=P=>P===null?-1:mod(fmod(P[0],p))*p+mod(fmod(P[1],p));
  function add(U,V){if(U===-1)return V;if(V===-1)return U;let x=Math.floor(U/p),y=U%p,u=Math.floor(V/p),v=V%p;if(x===u&&mod(y+v)===0)return -1;
   const m=x===u?mod(3*x*x*inv[mod(2*y)]):mod((v-y)*inv[mod(u-x)]),z=mod(m*m-x-u);return z*p+mod(m*(x-z)-y);}
  const neg=P=>P===-1?-1:Math.floor(P/p)*p+mod(-(P%p));return {p,red,add,neg};
 });
 const fingerprint=P=>fs.map(f=>f.red(P)),add=(A,B)=>fs.map((f,i)=>f.add(A[i],B[i])),sub=(A,B)=>fs.map((f,i)=>f.add(A[i],f.neg(B[i])));
 const layers=basis.map(P=>Array.from({length:2*B+1},(_,i)=>fingerprint(exactMul(i-B,P))));
 function half(id){let out=[];for(let i=-B;i<=B;i++)for(let j=-B;j<=B;j++)for(let h=-B;h<=B;h++)out.push({v:[i,j,h],point:add(add(layers[id][i+B],layers[id+1][j+B]),layers[id+2][h+B])});return out;}
 const L=half(0),R=half(3),M=new Map();for(const u of L){let k=u.point.join();if(!M.has(k))M.set(k,[]);M.get(k).push(u.v);}
 let rows=[];for(let i=0;i<target.length;i++){let hits=[];for(let t of [0,1,-1]){const aim=sub(fingerprint(target[i]),fingerprint(exactMul(t,tors)));
  for(const r of R){for(const l of M.get(sub(aim,r.point).join())||[]){const coeff=l.concat(r.v);const P=coeff.reduce((a,n,j)=>exactAdd(a,exactMul(n,basis[j])),exactMul(t,tors));if(key(P)===key(target[i]))hits.push({M:String(sourceM[basisIndices[i]]),coordinates:target[i].map(ftext),coeff,torsion:t});}}
 }rows.push(hits);}return rows;
}function determinant(a){return a.length===1?a[0][0]:a[0].reduce((n,v,j)=>n+(j%2?-1:1)*v*determinant(a.slice(1).map(r=>r.filter((_,k)=>k!==j))),0);}
const old=require("node:fs").readFileSync(require("node:path").join(__dirname,"../../../highrank/seed_3367_fullpoints.txt"),"utf8");
const rows=crosswalk(old,4);if(rows.some(a=>a.length!==1||a[0].torsion!==0))throw Error("nonunique transform");const result=rows.flat();const det=determinant(result.map(t=>t.coeff));if(Math.abs(det)!==9)throw Error("wrong index");console.log(JSON.stringify({columns:["P","L","M","A","B","C"],rows:result,determinant:det},null,2));