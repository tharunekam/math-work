'use strict';
const fs=require('node:fs'),path=require('node:path'),z=require('node:zlib'),crypto=require('node:crypto');
function auditWord(word,n){
 const pairs=Array.from({length:n},()=>new Uint16Array(n)),degree=new Uint16Array(n),triples=[],e=Array.from({length:n},()=>Array.from({length:n},()=>new Uint8Array(n)));
 for(let a=0,t=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++,t++)if(word[t]==='1'){
   degree[a]++;degree[b]++;degree[c]++;triples.push([a,b,c]);
   for(const [p,q,r]of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]]){pairs[p][q]++;e[p][q][r]=1;}}
 if(triples.length!==220)throw Error('edge count');
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)if(e[a][b][c]&&e[a][b][d]&&e[a][c][d]&&e[b][c][d])throw Error('tetrahedron');
 const singles=Array.from({length:n},(_,i)=>Array.from(degree, (d,j)=>j===i?-1:d-pairs[i][j]).sort((a,b)=>a-b).join(',')).sort().join(';');
 const doubles=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)doubles.push(Array.from(degree,(d,k)=>k===i||k===j?-1:d-pairs[i][k]-pairs[j][k]+e[i][j][k]).sort((a,b)=>a-b).join(','));
 return [singles,doubles.sort().join(';')];
}
const root=process.argv[2]||'.',get=n=>fs.readFileSync(path.join(root,n)),sha=x=>crypto.createHash('sha256').update(x).digest('hex');
const rr=get('ordinary220.txt'),words=rr.toString('ascii').trim().split(/\s+/),packed=z.gunzipSync(get('historical14.gz'));
if(words.length!==286||packed.length!==13156||sha(packed)!=='1387fe3cfad24e72c0bf51e72ad2c97c7cde4953a915be15381af93b1476f910')throw Error('raw count or digest mismatch');
const keys=new Set();for(let i=0;i<words.length;i++){let w='';for(let k=0;k<364;k++)w+=String(packed[46*i+(k>>3)]>>(k%8)&1);if(w!==words[i]||(packed[46*i+45]>>4))throw Error('bitwise input mismatch');const [single]=auditWord(w,14);keys.add(single);}
if(keys.size!==286)throw Error('one-deletion deck invariant failed');console.log(JSON.stringify({exact_masks:words.length,per_mask_edges:220,four_sets_per_mask:1001,distinct_single_deletion_decks:keys.size,packed_sha256:sha(packed)}));
