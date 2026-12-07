'use strict';
function auditScale(getSource,first,last){
const X={};
for(const [k,fn] of [['natural-schatten-tangents','approximate'],['raw-variance-assignment','approximate'],['finite-shape-sites','proposal'],['finite-shape-lower-sites','proposal']]){
const m={exports:{}};Function('require','module','exports',getSource(k)+'\nmodule.exports.__proposal='+fn+';')(()=>({}),m,m.exports);X[k]=m.exports.__proposal;
}
const r=100000001n,s=99999999n,P=1000000n,E=1000001n,d=8n*s-7n*r;
if(d<=0n||r*100000000n*P*P>d*s*E*E||r*r*P*P>d*100000000n*E*E)throw Error('scale implication');
const results=[];for(let n=first;n<=last;n++){
 const a=X['natural-schatten-tangents'](n);for(const f of Object.values(X)){const v=f(n);if(v.length!==n||v.some((x,i)=>x!==a[i]))throw Error('different naturals '+n);}
 const den=BigInt(n*n)*10n**18n,T=a.map((x,i)=>a.map((y,j)=>x*y*BigInt(Math.abs(i-j))));let err=0n,common=den;
 for(let i=0;i<n;i++){const w=T[i].reduce((s,v)=>s+v,0n)-den,e=w<0n?-w:w;if(e>err)err=e;
  for(let j=0;j<=i;j++){let v=0n;for(let k=0;k<n;k++)v+=T[i][k]<T[j][k]?T[i][k]:T[j][k];if(v<common)common=v;}}
 if(err*100000000n>den||common*8n*100000000n<den*r)throw Error('natural scale bracket at '+n);
 results.push({n,residualMaximumCeilingTrillionths:Number((err*10n**12n+den-1n)/den),overlapMinimumFloorBillionths:Number(common*10n**9n/den)});
}
return results;}
const path=require('node:path'),fs=require('node:fs'),root=path.resolve(process.argv[2]);
const get=k=>fs.readFileSync(path.join(root,k+'.js'),'utf8');const out=auditScale(get,51,99);console.log(JSON.stringify(out));
