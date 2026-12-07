import assert from 'node:assert/strict';
import {C, ids, read, exteriorDesign, hull40} from './charts.mjs';
function compatiblePM(d,indices){const E=d.D.map(q=>q.inside.map(x=>d.V.indexOf(x))),on=indices.map(x=>d.out[x]),colour=d.D.map(q=>on.reduce((m,p,k)=>q.outside.includes(p)?m|(1<<k):m,0)),by=Array.from({length:26+indices.length},()=>[]),bits=E.map(([a,b])=>(1<<a)|(1<<b));for(let e=0;e<130;e++){for(const a of E[e])by[a].push(e);for(let j=0;j<indices.length;j++)if(colour[e]>>j&1)by[26+j].push(e);}const used=[],found=[],all=(1<<indices.length)-1;let nodes=0;function dfs(vs,cs){nodes++;if(vs===(1<<26)-1){if(cs===all)found.push(used.slice().sort((a,b)=>a-b));return;}let best=null;for(let j=0;j<by.length;j++){if(j<26?(vs>>j&1):(cs>>(j-26)&1))continue;const z=by[j].filter(e=>!(bits[e]&vs)&&!(colour[e]&cs));if(!z.length)return;if(!best||z.length<best.length)best=z;}for(const e of best){used.push(e);dfs(vs|bits[e],cs|colour[e]);used.pop();}}dfs(0,0);return{nodes,found};}
function exactExtensions(ms,goal=27,budget=1e8){const n=ms.length,adj=Array.from({length:n},()=>new Uint8Array(n)),bit=ms.map(q=>q.reduce((s,e)=>s|(1n<<BigInt(e)),0n));let edgecount=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++){const x=bit[i]&bit[j];if(x&&(x&(x-1n))===0n){adj[i][j]=adj[j][i]=1;edgecount++;}}const deg=adj.map(q=>q.reduce((s,x)=>s+x,0)),all=Array.from({length:n},(_,i)=>i).sort((a,b)=>deg[b]-deg[a]||a-b),sol=[],found=[];let nodes=0,done=true;function dfs(cand){if(++nodes>budget){done=false;return;}if(sol.length===goal){found.push(sol.slice());return;}const order=[],labels=[];let rem=cand;let col=0;while(rem.length){const cls=[],other=[];col++;for(const v of rem){if(cls.every(u=>!adj[u][v])){cls.push(v);order.push(v);labels.push(col);}else other.push(v);}rem=other;}for(let i=order.length-1;i>=0&&sol.length+labels[i]>=goal;i--){const v=order[i];sol.push(v);const next=[];for(let j=0;j<i;j++)if(adj[v][order[j]])next.push(order[j]);if(next.length+sol.length>=goal)dfs(next);sol.pop();if(!done)return;}}dfs(all);return{n,edges:edgecount,nodes,done,found};}
function matchingCount(lines){const n=26,adj=lines.map((b,i)=>lines.reduce((a,c,j)=>i!==j&&!b.some(x=>c.includes(x))?a|(1<<j):a,0)),memo=new Map;function count(mask){if(!mask)return 1;if(memo.has(mask))return memo.get(mask);const a=31-Math.clz32(mask&-mask),rest=mask^(1<<a);let opts=rest&adj[a],v=0;while(opts){const bit=opts&-opts;opts^=bit;v+=count(rest^bit);}memo.set(mask,v);return v;}return{number:count((1<<26)-1),memo:memo.size,adj};}
const expected = JSON.parse(read('matching-receipt.json'));
const types = JSON.parse(read('core-triples.json'));
assert.deepEqual(types.map(t => matchingCount(t).number), expected.unrestrictedPerfectMatchings);
const results = [];
for (let i=0; i<3; i++) {
  const d = exteriorDesign(C[i], ids), plane = hull40(d)[1][0], rows=[];
  for (const fixedCount of [13,12,11,10]) {
    const indices=plane.slice(13-fixedCount);
    const pool=compatiblePM(d, indices);
    const s=exactExtensions(pool.found, 40-fixedCount);
    assert.equal(s.done, true);
    assert.equal(s.found.length, 1);
    const solution=s.found[0].map(j => pool.found[j].join(',')).sort();
    const catalogue=d.out.filter((_, j) => !indices.includes(j)).map(v => d.D.flatMap((q,e)=>q.outside.includes(v)?[e]:[]).join(',')).sort();
    assert.deepEqual(solution, catalogue);
    rows.push({fixedCount,seedPoints:indices.map(j=>d.out[j]),matchingNodes:pool.nodes,candidates:s.n,graphEdges:s.edges,cliqueNodes:s.nodes,completions:s.found.length});
  }
  results.push(rows);
}
assert.deepEqual(results, expected.extensions);
console.log(JSON.stringify(results));
