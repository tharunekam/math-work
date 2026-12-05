function audit(rows) {
  const data=[];
  for (const [n,...coeff] of rows) {
    const a=coeff.map(BigInt),N=a.reduce((s,x)=>s+x,0n),D=a.length-1;
    const get=j=>a[j]||0n, E=[1n,3n,6n,5n,1n];
    const c=Array.from({length:D+3},(_,i)=>{const d=i-1;return get(d)+get(d-1)-get(d+1)+(E[i]||0n);});
    if(c.some(x=>x<0n))throw Error('negative corrected deficit at '+n);
    const moments=(x,first)=>[0,1,2].map(k=>x.reduce((s,v,i)=>s+BigInt(i+first)**BigInt(k)*v,0n));
    const [tot,s,v]=moments(a,0),[ct,cs,cv]=moments(c,-1);
    if(ct!==N+16n||cs!==s+2n*N+18n||cv!==v+4n*s+36n)throw Error('moment identity '+n);
    const mode=x=>x.indexOf(x.reduce((u,w)=>u>w?u:w));
    const extremum=(x,j)=>x.slice(1).every((v,i)=>i<j?v>=x[i]:v<=x[i]);
    const m=mode(a),cm=mode(c);
    if(!extremum(c,cm))throw Error('corrected deficit profile has a valley at '+n);
    const vr=v*tot-s*s;
    data.push([n,m,cm-1,String(N),String(a[m]),String(c[cm]),String(vr),String(N*N)]);
  }
  return data;
}
const fs=require('node:fs'),path=require('node:path');
const p=process.argv[2]||path.join(__dirname,'../../enumeration/signed-sphere-polynomials-2-1024.csv');
const rows=fs.readFileSync(p,'utf8').trim().split(/\r?\n/).slice(1).map(r=>r.split(',').map(Number));
const data=audit(rows);
const csv='n,first_mode,defect_first_mode,order,peak,defect_peak,variance_numerator,variance_denominator\n'+data.map(r=>r.join(',')).join('\n')+'\n';
if(csv!==fs.readFileSync(path.join(__dirname,'exact-2-1024.csv'),'utf8'))throw Error('archive mismatch');
console.log('verified',data.length,'full original signed profiles');
