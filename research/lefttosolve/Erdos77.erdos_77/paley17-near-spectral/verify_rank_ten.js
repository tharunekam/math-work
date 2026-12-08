'use strict';
function verify(certificate){
 const V=Array.from({length:17},(_,i)=>i),residues=new Set(V.slice(1,9).map(i=>i*i%17));
 const sq=[1,2,4,8,9,13,15,16],aut=sq.flatMap(a=>V.map(b=>V.map(i=>(a*i+b)%17)));
 const adj=(i,j)=>Number(residues.has((i-j+17)%17)), seen=new Set();
 const split=(A,B)=>[A.filter((_,i)=>B>>i&1),A.filter((_,i)=>!(B>>i&1))];
 function det(matrix){const a=matrix.map(row=>row.map(BigInt)),n=a.length;let prev=1n,sg=1n;
  for(let j=0;j<n-1;j++){let i=j;while(i<n&&!a[i][j])i++;if(i===n)return 0n;
   [a[i],a[j]]=[a[j],a[i]];if(i!==j)sg=-sg;const p=a[j][j];
   for(let r=j+1;r<n;r++)for(let s=j+1;s<n;s++){
    const v=a[r][s]*p-a[r][j]*a[j][s];if(v%prev)throw Error('fraction-free division');a[r][s]=v/prev;
   }prev=p;
  }return sg*a[n-1][n-1];
 }
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const selected=certificate.columns;let determinantChecks=0,distinctRows=0;
 for(const local of certificate.orbits){
  const T=local.vertices,remaining=V.filter(x=>!T.includes(x));
  const labels=new Set(aut.map(p=>T.reduce((s,i)=>s+(1<<p[i]),0)));
  if(labels.size!==local.orbitSize)throw Error('affine class size');
  for(const key of labels){if(seen.has(key))throw Error('overlapping five-subsets');seen.add(key);}
  const cache=new Map();function row(mask){
   if(cache.has(mask))return cache.get(mask);
   const [I,J]=split(remaining,mask);
   if(I.length!==6||J.length!==6)throw Error('noncomplementary minor');
   const r=selected.map(s=>{const keep=T.filter((_,i)=>!(s>>i&1)),R=keep.concat(I),C=keep.concat(J);
    return det(R.map(i=>C.map(j=>adj(i,j))));});
   cache.set(mask,r);distinctRows++;return r;
  }
  let g=0n;
  for(const w of local.witnesses){const z=det(w.masks.map(row));
   if(String(z)!==w.det)throw Error('signed 20-by-20 determinant');g=gcd(g,z);determinantChecks++;}
  if(String(g)!==local.integerMinorGcd||!g)throw Error('maximal minor gcd');
  while(g%2n===0n)g/=2n;while(g%17n===0n)g/=17n;if(g!==1n)throw Error('additional exceptional prime');
 }
 if(seen.size!==6188||certificate.orbits.length!==50||determinantChecks!==111)throw Error('incomplete coverage');
 return {graph:'Paley(17)',characteristicsExcluded:[2,17],labelledFiveSetsCovered:seen.size,
  affineOrbits:certificate.orbits.length,checkedIntegerDeterminants:determinantChecks,distinctCoefficientRows:distinctRows,
  selectedMonomialColumns:selected,localMultilinearDimension:32,independentRows:20,allowedCornerEvaluations:12};
}
const certificate=require('./rank-ten-witnesses.json');
console.log(JSON.stringify(verify(certificate),null,2));
