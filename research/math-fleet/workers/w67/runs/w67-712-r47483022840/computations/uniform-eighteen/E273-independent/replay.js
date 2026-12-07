
function allSix(word){
 const on=Array.from({length:15},()=>new Uint16Array(15));let m=0,edges=0;
 for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)for(let k=j+1;k<15;k++)if(word[m++]==='1'){
  on[i][j]|=1<<k;on[i][k]|=1<<j;on[j][k]|=1<<i;edges++;
 }
 if(word.length!==455||edges!==273)throw Error('bad ordinary roster');
 const option=[];let nodes=0;
 function scan(next,mask,need,centres){
  nodes++;
  if(!need){for(let z=centres;z;z&=z-1)option.push([31-Math.clz32(z&-z),mask]);return;}
  for(let i=next;i<=15-need;i++){
   let can=centres&~(1<<i);
   for(let z=mask;z&&can;z&=z-1){const j=31-Math.clz32(z&-z);can&=~on[j][i];}
   if(can)scan(i+1,mask|(1<<i),need-1,can);
  }
 }
 scan(0,0,6,32767);return {option,nodes};
}
function wideSix(words){
 const counts=[0,0,0],centres=Array(16).fill(0);let nodes=0,options=0,compatiblePairs=0;
 for(const w of words){const z=allSix(w),a=z.option;
  centres[new Set(a.map(x=>x[0])).size]++;nodes+=z.nodes;options+=a.length;
  const adj=a.map(()=>[]);let max=Number(a.length>0);
  for(let i=0;i<a.length;i++)for(let j=0;j<i;j++){
   if(a[i][0]===a[j][0]||((a[i][1]>>a[j][0]&1)&&(a[j][1]>>a[i][0]&1)))continue;
   if(adj[i].some(k=>adj[j].includes(k)))throw Error('compatible triple of six-rows');
   adj[i].push(j);max=2;compatiblePairs++;
  }
  counts[max]++;
 }
 return {parents:words.length,counts,centres,nodes,options,compatiblePairs};
}

function verifyH27(words,directions){
 const hist={};let tested=0;const ns=15;
 for(const line of directions){
  const [ind,...R]=line.trim().split(/\s+/).map(Number),word=words[ind];if(R.length!==15||word.length!==455)throw Error('bad data');
  const blank=Array(15).fill(0);for(let i=0;i<15;i++)for(let j=0;j<i;j++){if((R[i]>>j&1)&&(R[j]>>i&1))throw Error('opposite arcs');if(!(R[i]>>j&1)&&!(R[j]>>i&1)){blank[i]|=1<<j;blank[j]|=1<<i;}}
  const holes=new Set;let E=0,A=0;for(const m of R)for(let x=m;x;x&=x-1)A++;
  let ix=0;for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)for(let k=j+1;k<15;k++){
   const m=1<<i|1<<j|1<<k,fo=[i,j,k].some(v=>(R[v]&(m^(1<<v)))===(m^(1<<v)));const e=word[ix++]==='1';
   if(e&&fo)throw Error('invalid assignment');if(!e&&!fo)holes.add(m);E+=e;
  }
  if(holes.size!==27||E!==273||A!==76)throw Error('wrong endpoint');
  const groups=[];for(let i=0;i<15;i++){let m=(1<<i)|blank[i];if(groups.includes(m))continue;const vs=[];for(let j=0;j<15;j++)if(m>>j&1)vs.push(j);if(vs.length!==5||!vs.every(v=>((1<<v)|blank[v])===m))continue;
   if(!vs.every((a,ia)=>vs.every((b,ib)=>ia>=ib||vs.every((c,ic)=>ib>=ic||holes.has(1<<a|1<<b|1<<c)))))throw Error('a clique triple is not a hole');groups.push(m);
  }
  if(!groups.some((a,i)=>groups.some((b,j)=>i!==j&&!(a&b))))throw Error('missing two hole cliques');
  hist[groups.length]=(hist[groups.length]||0)+1;tested++;
 }
 return {parents:words.length,directions:tested,cliques:hist};
}

const fs=require('node:fs'),{gunzipSync}=require('node:zlib'),assert=require('node:assert/strict');
function lines(path){return gunzipSync(fs.readFileSync(__dirname+'/'+path)).toString('ascii').trim().split(/\r?\n/);}
const wide=wideSix(lines('ordinary273.txt.gz')),sharp=verifyH27(lines('e273-h27.parents.gz'),lines('e273-h27.rows.tsv.gz'));
assert.deepEqual(wide,JSON.parse(fs.readFileSync(__dirname+'/six-receipt.json','utf8')));
assert.deepEqual(sharp,JSON.parse(fs.readFileSync(__dirname+'/clique-receipt.json','utf8')));
for(let k=0;k<=2;k++){
 let reachable=new Set([15*10+5*k]);for(let i=0;i<15-k;i++)reachable=new Set([...reachable].flatMap(x=>[0,4,7,9,10].map(a=>x-a)));
 assert.ok(!reachable.has(154));
}
console.log(JSON.stringify({wide,sharp,h28ForkCount:154}));