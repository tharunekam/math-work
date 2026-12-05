function gcd(a,b) {
  if (a<0n) a=-a;
  if (b<0n) b=-b;
  while (b) [a,b]=[b,a%b];
  return a;
}
function primitive(f) {
  let c=0n;
  for (const x of f) { c=gcd(c,x); if(c===1n)break; }
  if (!c) throw Error('zero polynomial');
  if(f[f.length-1]<0n)c=-c;
  return c===1n ? f : f.map(x=>x/c);
}
function divide(f,g) {
  const r=f.slice(), q=Array(f.length-g.length+1).fill(0n);
  for (let k=q.length-1;k>=0;k--) {
    q[k]=r[k+g.length-1];
    for (let j=0;j<g.length;j++)r[k+j]-=q[k]*g[j];
  }
  return r.every(x=>x===0n)?q:null;
}
function coprimePrime(f,p) {
  const mod=x=>(x%p+p)%p;
  const trim=a=>{while(a.length&&a[a.length-1]===0)a.pop();return a;};
  function inv(a) {
    let e=p-2,v=1;
    while(e){if(e%2)v=mod(v*a);a=mod(a*a);e=Math.floor(e/2);}
    return v;
  }
  const a=f.map(x=>Number(x%BigInt(p))).map(mod);
  if (!a[0]||!a[a.length-1])return false;
  let x=a,y=a.slice().reverse();
  while(y.length>1) {
    const z=inv(y[y.length-1]);
    while(x.length>=y.length) {
      const shift=x.length-y.length,c=mod(x[x.length-1]*z);
      for(let j=0;j<y.length;j++) x[j+shift]=mod(x[j+shift]-c*y[j]);
      trim(x);
    }
    [x,y]=[y,x];
  }
  return y.length===1;
}
function diskCount(f) {
  if(f.length===1)return 0;
  const a=f[0],b=f[f.length-1],d=f.length-1;
  if(a*a===b*b)throw Error('singular Schur step');
  if(a*a>b*b)return d-diskCount(f.slice().reverse());
  return 1+diskCount(primitive(f.slice(1).map((v,j)=>b*v-a*f[d-1-j])));
}
function census(rows) {
  const out=[];
  for(const [n,...r] of rows) {
    const total=r.reduce((a,b)=>a+b,0);let sum=0,median=r.findIndex(c=>(sum+=2*c)>=total);
    let f=r.map(BigInt),m=0,w=0;
    while(f.length>1) {let h=divide(f,[1n,1n]);if(!h)break;f=h;m++;}
    while(f.length>2) {let h=divide(f,[1n,1n,1n]);if(!h)break;f=h;w+=2;}
    const prime=[65521,65519,65497,65479,65449].find(p=>coprimePrime(f,p));
    if(!prime)throw Error('unresolved unit-circle test at '+n);
    const inside=diskCount(f),on=m+w;
    out.push([n,median,inside,on,r.length-1-inside-on,prime]);
  }
  return out;
}
// node unit-disk-census.cjs [original sphere CSV]. Input coefficient order is ascending.
const fs=require('node:fs'),path=require('node:path');
const input=process.argv[2]||path.join(__dirname,'../../enumeration/signed-sphere-polynomials-2-1024.csv');
const rows=fs.readFileSync(input,'utf8').trim().split(/\r?\n/).slice(1).map(x=>x.split(',').map(Number));
const out=census(rows);
const csv='n,first_median,inside,unit,outside,coprime_prime\n'+out.map(r=>r.join(',')).join('\n')+'\n';
if(csv!==fs.readFileSync(path.join(__dirname,'unit-disk-census.csv'),'utf8'))throw Error('certificate mismatch');
console.log('verified',out.length,'signed principal levels');
