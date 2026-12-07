import fs from 'node:fs';
import assert from 'node:assert/strict';
function analyze133(bases){const N=133,v=Array.from({length:N},(_,i)=>i),g=(x,k)=>x?1+11*Math.floor((x-1)/11)+(x-1+k)%11:0,table=new Uint8Array(N*N).fill(255),rows=[];for(const b of bases)for(let d=0;d<11;d++){const line=b.map(x=>g(x,d));for(let i=0;i<3;i++){const x=line[i],y=line[(i+1)%3],z=line[(i+2)%3];if(x===y||table[N*x+y]!==255)throw Error('repeated pair');table[N*x+y]=table[N*y+x]=z;}rows.push(line);}
if(rows.length!==2926)throw Error('line count');for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)if(table[i*N+j]===255||g(table[i*N+j],1)!==table[g(i,1)*N+g(j,1)])throw Error('coverage or symmetry');
const planes=new Map,hist={},mark=new Uint32Array(N),Q=new Uint8Array(N);let zstamp=0;for(let a=0;a<N;a++)for(let b=a+1;b<N;b++)for(let c=b+1;c<N;c++){const key=a+133*b+17689*c;let min=key;for(let j=1;j<11;j++){const[x,y,z]=[a,b,c].map(v=>g(v,j)).sort((u,v)=>u-v);min=Math.min(min,x+133*y+17689*z);}if(key!==min)continue;zstamp++;Q[0]=a;Q[1]=b;Q[2]=c;mark[a]=mark[b]=mark[c]=zstamp;let n=3;outer:for(let i=0;i<n;i++)for(let j=0;j<i;j++){const x=table[N*Q[i]+Q[j]];if(mark[x]!==zstamp){Q[n++]=x;mark[x]=zstamp;if(n>=67){n=133;break outer;}}}hist[n]=(hist[n]||0)+11;if(n===13){const aa=[...Q.slice(0,13)];for(let j=0;j<11;j++){const gA=aa.map(v=>g(v,j)).sort((x,y)=>x-y);planes.set(gA.join(','),gA);}}}
const total=Object.values(hist).reduce((a,b)=>a+b,0);if(total!==133*132*131/6)throw Error('triples census '+total);return{lines:rows.length,pairs:8778,hulls:hist,planes:[...planes.values()],rootPlanes:[...planes.values()].filter(q=>q.includes(0)).length};}
const data = JSON.parse(fs.readFileSync(new URL(process.argv[2] || './first-11-planes.json', import.meta.url), 'utf8'));
const result = analyze133(data.base_triples);
assert.deepEqual(result.hulls, data.hull_profile);
assert.equal(result.rootPlanes, data.rooted_planes);
assert.equal(result.planes.length, data.planes);
console.log(JSON.stringify({lines:result.lines, pairs:result.pairs, hulls:result.hulls, planes:result.planes.length, rooted:result.rootPlanes}));
