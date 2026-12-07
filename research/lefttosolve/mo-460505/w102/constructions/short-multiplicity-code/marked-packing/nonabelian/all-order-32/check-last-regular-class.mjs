function rootedHighCuts(T,rep) {
  const pop=x=>{x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24};
  const mask=b=>b.reduce((m,x)=>m|1<<x,0),orbits=rep.generators.map(b=>[...new Set(T.map(row=>mask(b.map(x=>row[x]))))]), B=Int32Array.from(orbits.flat());
  if(B.length!==72||new Set(B).size!==72)throw Error('blocks');
  const pair=Array.from({length:32},()=>new Uint8Array(32));
  for(const b of B)for(let x=0;x<32;x++)if((b>>>x)&1)for(let y=x+1;y<32;y++)if((b>>>y)&1)pair[x][y]=1;
  let tri=0;for(let x=0;x<32;x++)for(let y=x+1;y<32;y++)for(let z=y+1;z<32;z++)if(!pair[x][y]&&!pair[x][z]&&!pair[y][z])tri++;
  const cnt=Array(19).fill(0),cap=Array(19).fill(0);let nodes=0,multiplicity=0;const high=new Set();
  function dfs(Y,N) {
    nodes++;
    for(;;){
      const yy=Y,nn=N;
      for(let i=0;i<72;i++){
        const b=B[i],active=Y&b,absent=N&b,ny=pop(active);
        if(ny===3){if(absent)return;Y|=b}
        else if(ny===2&&pop(absent)===1)N|=b&~(Y|N);
      }
      if(pop(Y)>18||pop(N)>18)return;
      if(yy===Y&&nn===N)break;
    }
    const free=~(Y|N);
    if(free){const t=free&-free;dfs(Y|t,N);dfs(Y,N|t);return}
    const n=pop(Y);if(n<14)return;
    let nfull=0,dis=false;const F=[];
    for(let i=0;i<72;i++){const b=B[i];if((b&Y)===b){nfull++;if(!dis){for(const other of F)if(!(other&b)){dis=true;break}F.push(b)}}}
    if(nfull!==n-8)return;
    cnt[n]+=multiplicity;cap[n]+=multiplicity*(dis?1:3);
    for(const row of T) {let z=0,w=Y;while(w){const bit=31-Math.clz32(w&-w);z|=1<<row[bit];w&=w-1}high.add(z>>>0)}
  }
  for(const orbit of orbits){multiplicity=orbit.length;dfs(orbit[0],0)}
  let maximum=0;
  for(let n=14;n<=18;n++){
    if(cnt[n]%(n-8)||cap[n]%(n-8))throw Error('bad double-count');
    cnt[n]/=n-8;cap[n]=Math.min(729,cap[n]/(n-8));maximum+=cap[n]*n*(n-8)*(n-13)/6;
  }
  return {nodes,uncovered_triangles:tri,counts:cnt.slice(14),high:[...high].sort((a,b)=>a-b)};
}
import {readFileSync} from 'node:fs';
const [groups,reps,certificate]=process.argv.slice(2).map(f=>JSON.parse(readFileSync(f,'utf8')));
const q=certificate,T=groups.groups[q.group],c=reps.find(r=>r.group===q.group).classes[q.action_class];
const sets=rootedHighCuts(T,c);
const asMask=b=>b.reduce((m,x)=>m|(1<<x),0),seen=new Set(),blocks=new Set(c.generators.flatMap(b=>T.map(row=>asMask(b.map(x=>row[x])))));
if(blocks.size!==72||q.blocks.length!==72||q.blocks.some(b=>!blocks.has(asMask(b))))throw Error('different blocks');
if(sets.uncovered_triangles||sets.nodes!==q.whole_block_search_nodes)throw Error('different instance');
let max=0;
for(const bucket of q.buckets){
  const [a,b]=bucket.common_plane_blocks.map(asMask);
  if(!blocks.has(a)||!blocks.has(b)||(a&b))throw Error('the common original hosts must be disjoint');
  const n=bucket.chart_size;if(n<14||n>18)throw Error('nonpositive chart');
  for(const m of bucket.candidate_masks){
    if(seen.has(m)||!sets.high.includes(m)||m.toString(2).replaceAll('0','').length!==n||(m&a)!==a||(m&b)!==b)throw Error('invalid candidate');
    seen.add(m);
  }
  if(!bucket.candidate_masks.length)throw Error('empty bucket');
  max+=n*(n-8)*(n-13)/6;
}
const needed=14*32*243-6*496*81+4960*27;
if(seen.size!==sets.high.length||max!==q.maximum_cubic||needed!==q.forced_cubic||max>=needed)throw Error('missing cut or invalid bound');
console.log(JSON.stringify({chart_candidates:seen.size,rank_six_spans:q.buckets.length,maximum:max,required:needed}));
