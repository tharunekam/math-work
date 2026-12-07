"use strict";
const check=(v,s)=>{if(!v)throw Error(s);};
const abs=x=>x<0n?-x:x, dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0n);
const add=(a,b,k=1n,l=1n)=>a.map((t,i)=>k*t+l*b[i]);
const gram=B=>B.map(x=>B.map(y=>dot(x,y)));
const minor=(A,i,j)=>A.filter((_,n)=>n!==i).map(r=>r.filter((_,n)=>n!==j));
function det(A){if(!A.length)return 1n;if(A.length===1)return A[0][0];
  return A[0].reduce((s,t,j)=>s+(j%2?-1n:1n)*t*det(minor(A,0,j)),0n);}
function egcd(a,b){if(b===0n)return [abs(a),a<0n?-1n:1n,0n];const [g,u,v]=egcd(b,a%b);return [g,v,u-(a/b)*v];}
function step(B,c,q,degree){
  const r=B.length,D=B[0].length,G=gram(B),gdet=det(G),den=100003n;
  const row=Array.from({length:r},(_,i)=>c.reduce((s,cv,j)=>s+cv*((i+j)%2?-1n:1n)*det(minor(G,j,i)),0n));
  const normnum=dot(c,row),gamma=Array.from({length:D},(_,k)=>B.reduce((s,v,i)=>s+row[i]*v[k],0n));
  check(dot(gamma,gamma)===normnum*gdet,'dual normal squared norm');
  let pivot=B[0].slice(),value=c[0];const next=[];
  for(let i=1;i<r;i++){
    const [g,u,v]=egcd(value,c[i]);check(g>0n,'zero pair');
    const free=add(pivot,B[i],-c[i]/g,value/g);
    pivot=add(pivot,B[i],u,v);value=g;next.push(free);
  }
  if(value===-1n){pivot=pivot.map(x=>-x);value=1n;}
  check(value===1n&&dot(gamma,pivot)===gdet,'primitive complement');
  check(next.every(b=>dot(gamma,b)===0n)&&det(gram(next))===normnum,'lattice determinant ratio');
  check(normnum>=1n,'ambient integral lower volume');
  const scalars=c.map((_,i)=>BigInt((i+2)*(i+5))*7001n);
  const alpha=Array.from({length:D},(_,k)=>B.reduce((s,v,i)=>s+scalars[i]*v[k],0n));
  const phase=q*dot(c,scalars),round=(phase>=0n?(phase+den/2n)/den:-((-phase+den/2n)/den));
  const residue=phase-round*den;
  const lift=add(alpha,pivot,q**BigInt(degree),-(q**BigInt(degree-1))*round*den);
  check(dot(lift,gamma)===gdet*q**BigInt(degree-1)*residue,'denominator lift');
  const normal=dot(lift,gamma),gg=dot(gamma,gamma);
  const projected=add(lift,gamma,gg,-normal);
  check(dot(projected,gamma)===0n,'lower hyperplane projection');
  check(dot(projected,projected)+normal*normal*gg===dot(lift,lift)*gg*gg,'orthogonal lift identity');
  return next;
}
let stages=0;
for(let dim=1;dim<=6;dim++)for(let seed=1;seed<=5;seed++)for(const degree of [2,3]){
  let B=Array.from({length:dim},(_,i)=>Array.from({length:dim},(_,j)=>i===j?BigInt(3+seed):0n));
  while(B.length){
    const c=B.map((_,i)=>B.length===1?1n:i===0?2n:i===1?3n:BigInt((seed+2*i)%7-3));
    B=step(B,c,BigInt(2+seed),degree);stages++;
  }
}
let witnessCount=0,maxN=0,nonzeroErrors=0;
for(const P of [1009,2053])for(let d=1;d<=7;d++)for(const degree of [2,3])for(let seed=1;seed<=8;seed++){
  const a=Array.from({length:d},(_,i)=>(17*seed+7*(i+1)**3+11*seed*i*i)%P);
  const Q=3;let found=false;
  for(let n=1;n<=P;n++){
    let v=1;for(let j=0;j<degree;j++)v=(v*n)%P;
    const errors=a.map(x=>{const t=(v*x)%P;return Math.min(t,P-t);});
    if(errors.every(t=>Q*t<=P)){found=true;witnessCount++;maxN=Math.max(maxN,n);
      if(errors.some(Boolean))nonzeroErrors++;break;}
  }
  check(found,'no simultaneous witness');
}
check(nonzeroErrors===witnessCount,'finite runs only found a trivial multiple');
const receipt={integerLatticeDescendingSteps:stages,degreeTwoAndThreeRecurrences:witnessCount,
  nonzeroErrorWitnesses:nonzeroErrors,largestFirstPositiveWitness:maxN,allChecksPassed:true};
if(typeof module!=='undefined')console.log(JSON.stringify(receipt,null,2));
