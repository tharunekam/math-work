import {readFileSync,openSync,readSync,closeSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';
import {indexFragmentPairs,vectorCosetFilter} from '../../../short-domain/vector-coset-equivalences.mjs';
const folder=process.argv[2],labels=readFileSync(process.argv[3]);
assert.equal(createHash('sha256').update(labels).digest('hex'),'af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc');
const groups=new Uint32Array(labels.buffer,labels.byteOffset,labels.length/4),n=2187;
const table=new Int16Array(n*n),neg=new Int16Array(n),rep=new Int16Array(n);
for(let i=0;i<n;i++)for(let j=0;j<n;j++)table[n*i+j]=(i+j)%3+3*table[n*Math.floor(i/3)+Math.floor(j/3)];
const add=(x,y)=>table[n*x+y];
for(let i=0;i<n;i++){neg[i]=add(i,i);rep[i]=Math.min(i,neg[i]);}
const sub=(x,y)=>add(x,neg[y]),localDirs=Array.from({length:26},(_,x)=>x+1).filter(x=>x===rep[x]),G={n,rep,neg,localDirs,add,sub};
const lines=name=>readFileSync(join(folder,name),'utf8').trimEnd().split('\n').map(l=>l.split(' ').map(Number));
const templates=lines('templates.txt'),spaces=lines('spaces.txt'),rows=lines('fragments.txt').map(([i,k,...F],j)=>{assert.equal(i,j);assert.equal(k,F.length);return [null,F];});
assert.equal(templates.length,3744);assert.equal(spaces.length,11011);assert.equal(rows.length,3481);
const pairs=indexFragmentPairs(G,rows),fd=openSync(join(folder,'candidates.bin'),'r'),out=createHash('sha256'),buf=Buffer.alloc(6*8192),keep=Buffer.alloc(6*8192);
let current=-1,accept,tested=0,count=0;
try{for(;;){const size=readSync(fd,buf,0,buf.length);if(!size)break;assert.equal(size%6,0);let used=0;
 for(let p=0;p<size;p+=6){
  const h=buf.readUInt16LE(p),i=buf.readUInt16LE(p+2);
  if(h!==current){assert(h>current);current=h;accept=vectorCosetFilter(G,[41,...spaces[h]],pairs,groups).accepts;}
  tested++;if(accept(templates[i])){buf.copy(keep,used,p,p+6);used+=6;count++;}
 }
 out.update(keep.subarray(0,used));
}}finally{closeSync(fd);}
const sha=out.digest('hex'),reference=readFileSync(join(folder,'refined-candidates.bin'));
assert.equal(sha,createHash('sha256').update(reference).digest('hex'));
assert.equal(6*count,reference.length);
console.log(JSON.stringify({checked:tested,retained:count,independent_stream_sha256:sha}));
