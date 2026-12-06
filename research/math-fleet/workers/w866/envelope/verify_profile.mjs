import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';

const [phaseFile, cubicFile, tableFile] = process.argv.slice(2);
const hash = data => crypto.createHash('sha256').update(data).digest('hex');
const archive = fs.readFileSync(phaseFile);
assert.equal(hash(archive), 'b03260849bdf5d96adc93365f5652503e65673084cd99d9d6c10edf7dfe5aec1');
const fields = new Map(archive.toString().trim().split('\n').map(line => {
  const row=line.trim().split(/\s+/).map(Number);
  return [row[0], row];
}));
const cubics=new Map(fs.readFileSync(cubicFile,'utf8').trim().split('\n').slice(1).map(line=>{
  const [q,...coefficients]=line.split(',').map(Number);
  return [q,coefficients];
}));

function arithmetic(p,k,h) {
  if (k===1) return {add:(x,y)=>(x+y)%p, sub:(x,y)=>(x+p-y)%p, mul:(x,y)=>(x*y)%p};
  const coefficients=x=>Array.from({length:k},()=>{const d=x%p; x=Math.floor(x/p); return d;});
  const encode=xs=>xs.reduceRight((x,d)=>p*x+(d%p+p)%p,0);
  const modulus=coefficients(h);
  const add=(x,y)=>encode(coefficients(x).map((d,j)=>d+coefficients(y)[j]));
  const sub=(x,y)=>encode(coefficients(x).map((d,j)=>d-coefficients(y)[j]));
  const mul=(x,y)=>{
    const xs=coefficients(x), ys=coefficients(y), z=Array(2*k-1).fill(0);
    for(let i=0;i<k;i++) for(let j=0;j<k;j++) z[i+j]+=xs[i]*ys[j];
    for(let i=z.length-1;i>=k;i--) for(let j=0;j<k;j++) z[i-k+j]+=z[i]*modulus[j];
    return encode(z.slice(0,k));
  };
  return {add,sub,mul};
}
const baseCache=new Map(), sortedCache=new Map();
function getBase(family,q) {
  const key=family+q;
  if(baseCache.has(key)) return baseCache.get(key);
  const [,p,k,h,t,n,u0,v0]=fields.get(q), F=arithmetic(p,k,h);
  const times=a=>Array.from({length:q},(_,i)=>F.mul(a,i));
  let mod, marks=[];
  if(family==='Bose') {
    mod=q*q-1;
    const tTable=times(t), nTable=times(n);
    let u=u0, v=v0;
    for(let i=0;i<mod;i++) {
      if(u===1) marks.push(i);
      [u,v]=[v,F.sub(tTable[v],nTable[u])];
    }
    assert.deepEqual([u,v],[u0,v0]);
    assert.equal(marks.length,q);
  } else if(family==='Ruzsa') {
    const primesOf=[];
    let t=p-1;
    for(let j=2;j<=t;j++) if(t%j===0) {
      primesOf.push(j);
      while(t%j===0) t/=j;
    }
    const pow=(a,k)=>{let v=1;while(k){if(k%2)v=v*a%p;a=a*a%p;k=Math.floor(k/2);}return v;};
    let g=2;
    while(!primesOf.every(r=>pow(g,(p-1)/r)!==1))g++;
    mod=p*(p-1);
    for(let i=0;i<p-1;i++) marks.push(i+(p-1)*((i-pow(g,i)+p)%p));
    marks.sort((a,b)=>a-b);
  } else {
    assert.equal(family,'Singer');
    const [c,b,a]=cubics.get(q), C=times(c), B=times(b), A=times(a);
    mod=q*q+q+1;
    let x=1,y=0,z=0;
    for(let i=0;i<mod;i++) {
      if(z===0) marks.push(i);
      [x,y,z]=[C[z],F.add(x,B[z]),F.add(y,A[z])];
    }
    assert(x!==0 && y===0 && z===0);
    assert.equal(marks.length,q+1);
    const differences=new Uint8Array(mod);
    for(const a of marks) for(const b of marks) if(a!==b) {
      const d=(a+mod-b)%mod;
      assert.equal(differences[d],0);
      differences[d]=1;
    }
    assert.equal(differences.indexOf(0,1),-1);
  }
  const result={marks,mod};
  baseCache.set(key,result);
  return result;
}

const data=fs.readFileSync(tableFile), lines=data.toString().trim().split('\n');
assert.equal(lines.shift(),'m,family,q,d,start,width,gain');
const bounds=new Map(), coordinates=crypto.createHash('sha256');
let differences=0,sums=0;
const low=100,high=1029;
const exceptions=[];
assert.equal(lines.length,high-low+1);
for(const [index,row] of lines.entries()) {
  const [m0,family,...numbers]=row.split(',');
  const m=Number(m0), [q,d,start,width,gain]=numbers.map(Number);
  assert(gain===4 || gain===5);
  if(gain===4) exceptions.push(m);
  assert.equal(m,low+index);
  assert([m,q,d,start,width].every(Number.isSafeInteger));
  const {marks,mod}=getBase(family,q);
  assert(d>0 && m<=marks.length && start>=0 && start<marks.length);
  const key=[family,q,d].join(',');
  if(!sortedCache.has(key)) {
    const a=marks.map(x=>x*d%mod).sort((x,y)=>x-y);
    sortedCache.set(key,a.concat(a.map(x=>x+mod)));
  }
  const both=sortedCache.get(key);
  const a=both.slice(start,start+m).map(x=>x-both[start]+1);
  assert.equal(a.length,m);
  assert.equal(a[0],1);
  assert.equal(a.at(-1),width);
  assert(width<=(m-gain)**2);
  const diffs=new Uint8Array(width), seen=new Uint8Array(2*width+1);
  for(let j=0;j<m;j++) {
    if(j) assert(a[j]>a[j-1]);
    for(let i=0;i<=j;i++) {
      const s=a[j]+a[i]; assert.equal(seen[s],0); seen[s]=1;
      if(i<j) {const d=a[j]-a[i]; assert.equal(diffs[d],0); diffs[d]=1;}
    }
  }
  sums+=m*(m+1)/2; differences+=m*(m-1)/2;
  coordinates.update(m+':'+a.join(',')+'\n');
  bounds.set(m,width);
}
const windows={};
for(const gain of [4,5]) {
  const first=(low-gain)**2,last=(high-gain+1)**2-1;
  let certified=0, exactCoordinates=0;
  for(let n=first;n<=last;++n) {
    const r=Math.floor(Math.sqrt(n)), m=r+gain;
    assert(r*r<=n && n<(r+1)*(r+1));
    if(gain===4 || !exceptions.includes(m)) {
      assert(bounds.get(m)<=n); certified++;
    }
    if(bounds.get(m)<=n) exactCoordinates++;
  }
  windows[gain]={first,last,certified,exactCoordinates};
}
const firstFive=exceptions.length ? Math.max(...exceptions)+1 : low;
console.log(JSON.stringify({input_sha256:hash(data),phase_sha256:hash(archive),
  coordinates_sha256:coordinates.digest('hex'),rulers:bounds.size,orders:[low,high],
  five_excluded_orders:exceptions,uninterrupted_five:[(firstFive-5)**2,(high-4)**2-1],
  windows,sums,differences,outcome:'passed'},null,2));
