'use strict';
// Cross-check complete and nonprincipal character averages against exact counts.
const rows=[
  [0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,3313,3722,5090,5665,7016],
  [2,3,6,28,40],
];

function check(row) {
  const n=row.length, N=n**3, L=row[n-1]-row[0], q=3*L+1;
  const labels=new Set();
  for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
    const label=row[i]+row[j]+row[k];
    if(labels.has(label))throw Error('row is not B3');
    labels.add(label);
  }
  const m=Math.floor(n/2), d=n-m;
  let radial=0, signed=0;
  for(let r=1;r<q;r++){
    let real=0, imag=0, earlyReal=0, earlyImag=0;
    for(let i=0;i<n;i++){
      const angle=2*Math.PI*((r*(row[i]-row[0]))%q)/q;
      real+=Math.cos(angle);imag+=Math.sin(angle);
      if(i<m){earlyReal=real;earlyImag=imag;}
    }
    radial+=(real**2+imag**2)**3/N;
    signed+=((real-earlyReal)*earlyReal+(imag-earlyImag)*earlyImag)*
      (earlyReal**2+earlyImag**2)**2/N;
  }
  const T=6*n**3-9*n**2+4*n;
  const common=(q-1)*N;
  const numerator=q*T-N**2;
  const signedNumerator=-d*m**5;
  const radialError=Math.abs(radial/(q-1)-numerator/common);
  const signedError=Math.abs(signed/(q-1)-signedNumerator/common);
  if(radialError>1e-9 || signedError>1e-9)throw Error('character average mismatch');
  return {n,q,properTripleMultisets:labels.size,radialSixth:[numerator,common],
    mixedSixth:[signedNumerator,common],radialError,signedError};
}
console.log(JSON.stringify(rows.map(check),null,2));