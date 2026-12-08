'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
'use strict';

function arithmeticRows(window) {
 const vertices=Array.from({length:17},(_,i)=>i), rest=vertices.filter(i=>!window.includes(i)), residues=new Set([1,2,4,8,9,13,15,16]),power=[1,3,9,27,54,108,216], sz=m=>m.toString(2).replaceAll('0','').length;
 function determinant(a){let previous=1,sign=1;for(let k=0;k<a.length-1;k++){let j=k;while(j<a.length&&!a[j][k])j++;if(j===a.length)return 0;if(j!==k){[a[k],a[j]]=[a[j],a[k]];sign=-sign;}const pivot=a[k][k];for(let i=k+1;i<a.length;i++)for(let l=k+1;l<a.length;l++){let z=pivot*a[i][l],w=a[i][k]*a[k][l];if(!Number.isSafeInteger(z)||!Number.isSafeInteger(w)||!Number.isSafeInteger(z-w))throw Error('unsafe integer product');let v=(z-w)/previous;if(!Number.isSafeInteger(v))throw Error('inexact small Bareiss quotient');a[i][l]=v;}previous=pivot;}return sign*a.at(-1).at(-1);}
 const shifts=Array.from({length:128},(_,m)=>power.reduce((a,x,i)=>a+x*((m>>i)&1),0)),raw=[];
 for(let mask=0;mask<512;mask++)if(sz(mask)===5){const I=rest.filter((_,i)=>(mask>>i)&1),J=rest.filter((_,i)=>!((mask>>i)&1));
    raw.push(shifts.map((_,m)=>{let W=window.filter((_,i)=>!((m>>i)&1)),r=W.concat(I),c=W.concat(J);return determinant(r.map(i=>c.map(j=>Number(residues.has((j-i+17)%17)))));}));}
 return shifts.slice(0,8).flatMap(shift=>raw.map(r=>{let a=new Int16Array(432);r.forEach((v,i)=>a[shift+shifts[i]]=v);return a;}));
}
function modularMinor(rows,p,seed){
 const n=rows.length,m=rows[0].length,mod=x=>(x%p+p)%p;let z=seed>>>0;function next(){return z=(Math.imul(1664525,z)+1013904223)>>>0;}
 function perm(k){let a=Array.from({length:k},(_,i)=>i);if(seed)for(let i=k-1;i>0;i--){let j=next()%(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
 let R=perm(n),C=perm(m),base=[],ri=[],ci=[];const inv=Array.from({length:p},(_,i)=>i?Array.from({length:p},(_,k)=>k).find(k=>i*k%p===1):0);for(const i of R){let a=Int16Array.from(C,j=>mod(rows[i][j]));for(let k=0;k<m;k++){let v=a[k];if(!v)continue;if(base[k]){let old=base[k];for(let j=k;j<m;j++)a[j]=mod(a[j]-v*old[j]);}else{let u=inv[v];for(let j=k;j<m;j++)a[j]=a[j]*u%p;base[k]=a;ci.push(C[k]);ri.push(i);break;}}if(ri.length===326)break;}return {prime:p,seed,ri,ci};}

function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function contrastTargets(){const Q=[-4n,-1n,1n],w=[1,3,9];return [0,1,2].map(a=>{let x=Array(432).fill(0n),[b,c]=[0,1,2].filter(i=>i!==a);for(let i=0;i<3;i++)for(let j=0;j<3;j++){const k=w[b]*i+w[c]*j,v=Q[i]*Q[j];x[k+w[a]]+=v;x[k+27]-=v}return x})}
function coefficients(rows,m,targets){
 const n=m.ri.length, C=m.ci.map(j=>m.ri.map(i=>BigInt(rows[i][j])).concat(targets.map(t=>t[j]))),d=targets.length;let prev=1n,sign=1n;
 for(let k=0;k<n-1;k++){let j=k;while(j<n&&C[j][k]===0n)j++;if(j===n)throw Error('singular');if(j!==k){[C[j],C[k]]=[C[k],C[j]];sign=-sign}const base=C[k],pivot=base[k];for(let i=k+1;i<n;i++){const a=C[i],v=a[k];for(let j=k+1;j<n+d;j++)a[j]=(pivot*a[j]-v*base[j])/prev;}prev=pivot}
 const det=sign*C[n-1][n-1],res=[];
 for(let t=0;t<d;t++){let values=Array(n).fill(0n);
  for(let i=n-1;i>=0;i--){let a=det*C[i][n+t];for(let j=i+1;j<n;j++)a-=C[i][j]*values[j];if(a%C[i][i])throw Error('fraction');values[i]=a/C[i][i]}
  let div=values.reduce((g,z)=>gcd(g,z),det);if(det<0n)div=-div;
  let scalar=det/div,w=values.map(z=>z/div);const out=Array(432).fill(0n);
  for(let i=0;i<n;i++)if(w[i])for(let j=0;j<432;j++)if(rows[m.ri[i]][j])out[j]+=w[i]*BigInt(rows[m.ri[i]][j]);
  if(out.some((x,j)=>x!==scalar*targets[t][j]))throw Error('target '+t+' not in rowspace');
  res.push(String(scalar));
 }
 return res;
}
const orbit=JSON.parse(fs.readFileSync(path.join(__dirname,'contrast-recipes.json'),'utf8'));
if(process.argv[2]==='--single'){
 const o=Number(process.argv[3]),n=Number(process.argv[4]),s=orbit[o],r=s.recipes[n];
 assert.deepEqual(r.w.slice(0,4),s.triple.concat(s.fourth));
 const rows=arithmeticRows(r.w),m=modularMinor(rows,r.p,r.seed);
 assert.equal(m.ri.length,326);
 const scales=coefficients(rows,m,contrastTargets());
 assert.deepEqual(scales,r.scales);
 console.log(JSON.stringify(scales));
}else{
 const sp=require('node:child_process').spawnSync,squares=[1,2,4,8,9,13,15,16],out=[],marked=new Set();
 for(let o=0;o<orbit.length;o++){
  let s=orbit[o],gs=[0n,0n,0n];
  for(let j=0;j<s.recipes.length;j++){
   const job=sp(process.execPath,[__filename,'--single',String(o),String(j)],{encoding:'utf8'});
   assert.equal(job.status,0,String(job.stderr)); const scale=JSON.parse(job.stdout);
   gs=gs.map((g,i)=>gcd(g,BigInt(scale[i]))); assert.deepEqual(gs.map(String),s.recipes[j].gcd);
  }
  assert.deepEqual(gs.map(String),s.multipliers);
  for(const g of gs)assert.equal(591872n%g,0n);
  for(const a of squares)for(let b=0;b<17;b++){
   let t=s.triple.map(i=>(a*i+b)%17),l=(a*s.fourth+b)%17;assert.ok(!t.includes(l));
   for(let i=0;i<3;i++)marked.add(t[i]+':'+t.filter((_,j)=>j!==i).sort((a,b)=>a-b).join(','));
  }
  out.push({triple:s.triple,fourth:s.fourth,combinations:s.recipes.length,multipliers:s.multipliers});
 }
 assert.equal(marked.size,2040);
 console.log(JSON.stringify({uniformMultiplier:591872,markedTriples:marked.size,results:out},null,2));
}
