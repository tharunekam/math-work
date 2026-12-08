'use strict';
function det(a){let q=a.map(r=>r.map(BigInt)),n=q.length,s=1n,b=1n;for(let i=0;i<n-1;i++){let j=i;while(j<n&&!q[j][i])j++;if(j===n)return 0;[q[i],q[j]]=[q[j],q[i]];if(i!==j)s=-s;let p=q[i][i];for(j=i+1;j<n;j++)for(let k=i+1;k<n;k++)q[j][k]=(q[j][k]*p-q[j][i]*q[i][k])/b;b=p;}return Number(s*q[n-1][n-1]);}
function rk(A,p){let a=A.map(r=>r.map(c=>(c%p+p)%p)),m=a.length,n=a[0]?.length||0,r=0,ps=[];for(let j=0;j<n;j++){let i=r;while(i<m&&!a[i][j])i++;if(i===m)continue;[a[r],a[i]]=[a[i],a[r]];let inv=1;while(a[r][j]*inv%p!==1)inv++;a[r]=a[r].map(x=>x*inv%p);for(let l=0;l<m;l++)if(l!==r&&a[l][j]){let q=a[l][j];a[l]=a[l].map((x,t)=>(x-q*a[r][t]+p*p)%p);}ps.push(j);r++;}const K=[];for(let j=0;j<n;j++)if(!ps.includes(j)){let v=Array(n).fill(0);v[j]=1;ps.forEach((c,i)=>v[c]=(p-a[i][j])%p);K.push(v);}return {r,ps,K,rows:a.slice(0,r)};}
function rankNineCertificate(){
 const V=Array.from({length:17},(_,i)=>i),sq=new Set(V.slice(1,9).map(t=>t*t%17));
 const adj=(i,j)=>Number(sq.has((i-j+17)%17)),T=[0,1,2],others=V.slice(3);
 const chosen=[6554,7108,6826,4732,3163,6584,1485,4887,2414,1273,5976];
 const basis=[
  [0,-1,1,0,0,0,0,0],[0,-1,0,0,1,0,0,0],[-4,-1,0,1,0,0,0,0],
  [-4,-1,0,0,0,1,0,0],[-4,-1,0,0,0,0,1,0],[-4,-5,0,0,0,0,0,1]];
 const choices=chosen.map(mask=>{
  const I=others.filter((_,i)=>mask>>i&1),J=others.filter((_,i)=>!(mask>>i&1));
  if(I.length!==7||J.length!==7)throw Error('invalid subdivision');
  const poly=Array.from({length:8},(_,s)=>{
    const W=T.filter((_,i)=>!(s>>i&1));
    return det(W.concat(I).map(i=>W.concat(J).map(j=>adj(i,j))));
  });
  const projection=[2,4,3,5,6,7].map(j=>poly[j]);
  if(poly.some((v,j)=>basis.reduce((u,row,i)=>u+row[j]*projection[i],0)!==v))throw Error('polynomial decomposition');
  // Independently interpolate the coefficient comparison using all 0/1 substitutions.
  for(let s=0;s<8;s++){
    const R=T.concat(I),C=T.concat(J);
    const value=det(R.map(i=>C.map(j=>i===j?(s>>i)&1:adj(i,j))));
    const via=poly.reduce((z,v,j)=>(s&j)===j?z+v:z,0);
    if(value!==via)throw Error('multilinear interpolation');
  }
  return {extraRows:I,extraColumns:J,poly,projection};
 });
 const minor=det(choices.slice(0,6).map(x=>x.projection));
 if(Math.abs(minor)!==1088)throw Error('exceptional characteristic');
 const pop=x=>(x&1)+(x>>1&1)+(x>>2&1);
 const shortcut=choices.slice(6);
 const cd=shortcut[0].poly.map((a,i)=>a-shortcut[1].poly[i]);
 if(JSON.stringify(cd)!==JSON.stringify([0,-68,0,0,68,0,0,0]))throw Error("wrong diagonal difference");
 const constant=shortcut[2].poly.reduce((s,a,i)=>{s[pop(i)]+=a;return s;},[0,0,0,0]);
 if(JSON.stringify(constant)!==JSON.stringify([16,4,-4,0]))throw Error("wrong constant quadratic");
 const shifted=choices.slice(0,6).map(x=>x.poly.map((_,i)=>x.poly.reduce((s,a,j)=>(j&i)===i?s+a*9**pop(j^i):s,0)));
 const rowBasis17=rk(shifted,17).rows;
 const firstLift=shifted.map(s=>[s[1],s[2],s[4],s[0]/17]);
 if(firstLift.some(r=>!Number.isInteger(r[3])))throw Error('base not integral');
 const aug=rk(firstLift,17).rows;
 const expected=[[0,1,15,0,1,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]];
 if(JSON.stringify(rowBasis17)!==JSON.stringify(expected)||JSON.stringify(aug)!==JSON.stringify([[1,15,1,0],[0,0,0,1]]))throw Error('bad rank-17 obstruction');
 const delta=shortcut[3].poly.map((a,i)=>a-shortcut[4].poly[i]);
 const value9=delta.reduce((s,a,j)=>s+a*9**pop(j),0),gradient9=[0,1,2].map(i=>delta.reduce((s,a,j)=>s+(j>>i&1?a*9**(pop(j)-1):0),0));
 if(value9%17!==0||value9%289===0||gradient9.some(x=>x%17!==0))throw Error("bad two-minor ramification proof");
 return {shortcutMasks:[1485,4887,2414,1273,5976],difference:cd,constantCoefficients:constant,ramifiedValue:value9,ramifiedGradient:gradient9,graph:'P(17)',triple:T,monomials:['1','x','y','xy','z','xz','yz','xyz'],choices,integralBasis:basis,
          coefficientDeterminant:minor,shiftedBasisMod17:rowBasis17,degreeOneLiftBasisMod17:aug};
}
console.log(JSON.stringify(rankNineCertificate(),null,2));
