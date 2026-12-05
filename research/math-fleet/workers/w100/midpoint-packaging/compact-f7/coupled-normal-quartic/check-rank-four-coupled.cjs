'use strict';

function certifyCoupledQuartic(certificate){
  const dimension=4;
  const zero=()=>Array(dimension).fill(0);
  const dot=(a,b)=>a.reduce((sum,x,i)=>sum+x*b[i],0);
  const product=(a,b)=>[
    a[0]*b[3]+a[3]*b[0]+2*a[3]*b[3],
    a[1]*b[3]+a[3]*b[1],
    2*a[3]*b[3],
    a[0]*b[0]+a[1]*b[1]+2*(a[0]*b[3]+a[3]*b[0]+a[2]*b[3]+a[3]*b[2])+3*a[3]*b[3]
  ];
  const triples=[];
  for(let i=0;i<dimension;i++)for(let j=i;j<dimension;j++)for(let k=j;k<dimension;k++)triples.push([i,j,k]);
  function derivativeTensor(column,a,b){
    const result=zero();
    if(column<16)return result;
    const triple=triples[column-16];
    for(let i=0;i<dimension;i++)for(let j=0;j<dimension;j++)for(let k=0;k<dimension;k++){
      const indices=[i,j,k].sort((u,v)=>u-v);
      if(indices.every((value,h)=>value===triple[h]))result[i]+=a[j]*b[k];
    }
    return result;
  }
  function residual(u,map,direction){
    const F=product(u,u),m=map(u),mf=map(F),cmu=product(m,u);
    const normal=5*dot(mf,F)-4*dot(cmu,F);
    const cD=product(u,direction(u,u)),dF=direction(u,F);
    const ccm=product(u,cmu),cmf=product(u,mf),cmF=product(m,F);
    return [normal,...u.map((_,i)=>2*cD[i]-4*dF[i]+4*ccm[i]+10*cmf[i]-4*cmF[i])];
  }
  function columnResidual(u,column){
    function matrixUnit(a){
      const value=zero();
      if(column<16)value[Math.floor(column/4)]=a[column%4];
      return value;
    }
    return residual(u,matrixUnit,(a,b)=>derivativeTensor(column,a,b));
  }
  function determinant(rows){
    const a=rows.map(row=>row.map(BigInt));
    let previous=1n,sign=1n;
    for(let i=0;i<a.length-1;i++){
      let row=i;
      while(row<a.length&&a[row][i]===0n)row++;
      if(row===a.length)return 0n;
      if(row!==i){[a[i],a[row]]=[a[row],a[i]];sign=-sign;}
      const pivot=a[i][i];
      for(let r=i+1;r<a.length;r++){
        for(let j=i+1;j<a.length;j++){
          const numerator=pivot*a[r][j]-a[r][i]*a[i][j];
          if(numerator%previous!==0n)throw Error('inexact Bareiss division');
          a[r][j]=numerator/previous;
        }
        a[r][i]=0n;
      }
      previous=pivot;
    }
    return sign*a[a.length-1][a.length-1];
  }
  const counterexample=([x,y,t,z])=>[-y,x-4*z,-2*y,0];
  for(let x=0;x<=4;x++)for(let y=0;y<=4;y++)for(let t=0;t<=4;t++)for(let z=0;z<=4;z++){
    if(residual([x,y,t,z],counterexample,zero)[0]!==0)throw Error('failed scalar identity');
  }
  const matrix=certificate.rows.map(([u,component])=>Array.from({length:36},(_,column)=>columnResidual(u,column)[component]));
  const det=determinant(matrix),prime=BigInt(certificate.prime);
  const residue=(det%prime+prime)%prime;
  if(det.toString()!==certificate.determinant||Number(residue)!==certificate.determinant_mod_prime||residue===0n)
    throw Error('failed determinant certificate');
  return {rows:matrix.length,columns:matrix[0].length,determinant:det.toString(),residue:Number(residue)};
}

const fs=require('node:fs');
const path=require('node:path');
const file=path.join(__dirname,'rank-four-coupled-certificate.json');
console.log(certifyCoupledQuartic(JSON.parse(fs.readFileSync(file,'utf8'))));
