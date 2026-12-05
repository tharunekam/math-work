import {readFileSync} from 'node:fs';
import {pool} from './two-marked-family.mjs';
const rootMemo=new Map,kernelMemo=new Map;
function sourcePencil(a,b,H,Cmax,start=1){const gcd0=(a,b)=>{while(b)[a,b]=[b,a%b];return a},common=gcd0(a,b),R=rootMemo.get(H)||Array.from({length:H+1},(_,x)=>{let r=[];for(let j=0;j<x;j++)if((j*j-1)%x===0)r.push(j);return r});rootMemo.set(H,R);function kernelLine(s){let key=s+','+H;if(kernelMemo.has(key))return kernelMemo.get(key);let v=Float64Array.from({length:H+1},(_,x)=>s*x+1),limit=Math.floor(Math.sqrt(s*H+1)),sieve=new Uint8Array(limit+1);for(let p=2;p<=limit;p++){if(sieve[p])continue;for(let n=p*p;n<=limit;n+=p)sieve[n]=1;if(s%p===0)continue;let m=p*p,u=s%m,w=m,t=1,z=0;while(w){let h=Math.floor(u/w);[u,w]=[w,u-h*w];[t,z]=[z,t-h*z]}let x=(-t%m+m)%m;for(;x<=H;x+=m)while(v[x]%m===0)v[x]/=m}kernelMemo.set(key,v);return v}
let A=kernelLine(a),B=kernelLine(b),hits=new Map,tests=0;for(let x=H;x>=start;x--){let g=gcd0(A[x],B[x]),d=A[x]/g*(B[x]/g);if(d>Cmax*x+1)continue;if(!Number.isSafeInteger(d))throw Error('bound');let s0=g*Math.round(Math.sqrt((1+a*x)/A[x]))*Math.round(Math.sqrt((1+b*x)/B[x])),lim=Math.floor(Math.sqrt((Cmax*x+1)/d));for(let r of R[x]){let z=s0*r%x;if(!z)z=x;for(;z<=lim;z+=x){let c=(d*z*z-1)/x;if(!Number.isSafeInteger(c))throw Error('integrality');if(c<=0||c>Cmax||c===a||c===b||gcd0(common,c)!==1)continue;tests++;let v=hits.get(c);if(v===undefined){if(x>=start+2)hits.set(c,x)}else if(typeof v==='number'){if(x>=start+1)hits.set(c,[v,x])}else v.push(x)}}}
let multiple=[];for(let [c,L]of hits)if(Array.isArray(L)&&L.length>=3)multiple.push({abc:[a,b,c].sort((u,v)=>u-v),marks:L.reverse()});return {tests,multiple}}

const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const sources=read('models.json').concat(read('fourmarks-projective-three-src.json'));
const known=new Set(sources.map(r=>String(r.abc))),pairs=new Map,models=new Map;
for(const row of sources)for(const [i,j] of [[0,1],[0,2],[1,2]]) {
  const pair=[row.abc[i],row.abc[j]];
  pairs.set(String(pair),pair);
}
let events=0;
for(const [a,b] of pairs.values()){
  const scan=sourcePencil(a,b,8192,1e12);
  events+=scan.tests;
  for(const row of scan.multiple) {
    const key=String(row.abc);
    if(models.has(key)&&String(models.get(key).marks)!==String(row.marks))throw Error('Pencil intersection mismatch');
    models.set(key,row);
  }
}
const outside=[];
let four=0, five=0;
for(const row of models.values()){
  const radius=row.marks.length>=4?5:4;
  const marked=pool(...row.abc.map(BigInt),[0n,...row.marks.map(BigInt)],radius);
  if(marked.length>=4){four++;if(!known.has(String(row.abc)))outside.push({abc:row.abc,marks:marked})}
  if(marked.length>=5)five++;
}
if(pairs.size!==251||events!==849423021||models.size!==854||four!==114||five!==7)throw Error('Pencil replay mismatch');
const expected=read('pencil-external-models.json');
if(outside.length!==29||outside.some(r=>!expected.some(e=>String(e.abc)===String(r.abc)&&String(e.marks)===String(r.marks))))throw Error('Four-mark ledger changed');
console.log(JSON.stringify({pairs:pairs.size,events,models:models.size,four,five,external:outside,...(process.argv.includes('--all')?{all_models:[...models.values()]}:{})}));
