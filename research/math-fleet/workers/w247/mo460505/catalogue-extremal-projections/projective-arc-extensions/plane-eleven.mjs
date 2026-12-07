import assert from 'node:assert/strict';
import {C, ids, generators, read, exteriorDesign, chart66, chartTemplate, templateGroup} from './charts.mjs';
function planeSeeds(d,planes,group,n){
 const ms=d.out.map(p=>d.D.flatMap((q,e)=>q.outside.includes(p)?[e]:[])),key=q=>q.slice().sort((a,b)=>a-b).join(','),idx=new Map(ms.map((q,i)=>[key(q),i]));
 const G=group.map(g=>ms.map(q=>idx.get(key(q.map(e=>g.E[e])))));if(G.some(g=>g.includes(undefined)))throw Error();
 const known=new Set,result=[];for(const h of planes){const sel=[];function rec(s){if(sel.length===n){const k=key(sel);if(known.has(k))return;result.push(sel.slice());for(const g of G)known.add(key(sel.map(x=>g[x])));return;}for(let i=s;i<=h.length-(n-sel.length);i++){sel.push(h[i]);rec(i+1);sel.pop();}}rec(0);}
 return{seeds:result,labelled:known.size,G};
}
function compatiblePM(d,indices){const E=d.D.map(q=>q.inside.map(x=>d.V.indexOf(x))),on=indices.map(x=>d.out[x]),colour=d.D.map(q=>on.reduce((m,p,k)=>q.outside.includes(p)?m|(1<<k):m,0)),by=Array.from({length:26+indices.length},()=>[]),bits=E.map(([a,b])=>(1<<a)|(1<<b));for(let e=0;e<130;e++){for(const a of E[e])by[a].push(e);for(let j=0;j<indices.length;j++)if(colour[e]>>j&1)by[26+j].push(e);}const used=[],found=[],all=(1<<indices.length)-1;let nodes=0;function dfs(vs,cs){nodes++;if(vs===(1<<26)-1){if(cs===all)found.push(used.slice().sort((a,b)=>a-b));return;}let best=null;for(let j=0;j<by.length;j++){if(j<26?(vs>>j&1):(cs>>(j-26)&1))continue;const z=by[j].filter(e=>!(bits[e]&vs)&&!(colour[e]&cs));if(!z.length)return;if(!best||z.length<best.length)best=z;}for(const e of best){used.push(e);dfs(vs|bits[e],cs|colour[e]);used.pop();}}dfs(0,0);return{nodes,found};}
function exactExtensions(ms,goal=27,budget=1e8){const n=ms.length,adj=Array.from({length:n},()=>new Uint8Array(n)),bit=ms.map(q=>q.reduce((s,e)=>s|(1n<<BigInt(e)),0n));let edgecount=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++){const x=bit[i]&bit[j];if(x&&(x&(x-1n))===0n){adj[i][j]=adj[j][i]=1;edgecount++;}}const deg=adj.map(q=>q.reduce((s,x)=>s+x,0)),all=Array.from({length:n},(_,i)=>i).sort((a,b)=>deg[b]-deg[a]||a-b),sol=[],found=[];let nodes=0,done=true;function dfs(cand){if(++nodes>budget){done=false;return;}if(sol.length===goal){found.push(sol.slice());return;}const order=[],labels=[];let rem=cand;let col=0;while(rem.length){const cls=[],other=[];col++;for(const v of rem){if(cls.every(u=>!adj[u][v])){cls.push(v);order.push(v);labels.push(col);}else other.push(v);}rem=other;}for(let i=order.length-1;i>=0&&sol.length+labels[i]>=goal;i--){const v=order[i];sol.push(v);const next=[];for(let j=0;j<i;j++)if(adj[v][order[j]])next.push(order[j]);if(next.length+sol.length>=goal)dfs(next);sol.pop();if(!done)return;}}dfs(all);return{n,edges:edgecount,nodes,done,found};}
function smallBlocking(lines,require,size){let total=0,witness;const v=Array(13).fill(0);function dfs(i,left){if(!left){if(lines.every(l=>l.reduce((s,j)=>s+v[j],0)>=require)){total++;if(!witness)witness=v.slice();}return;}if(i===13||3*(13-i)<left)return;for(let j=0;j<=Math.min(left,3);j++){v[i]=j;dfs(i+1,left-j);v[i]=0;}}dfs(0,size);return{size,total,witness};}
const receipt = JSON.parse(read('plane-eleven-receipt.json'));
const results = [];
for (let k=0;k<3;k++) {
  const d=exteriorDesign(C[k],ids), h=chart66(d), t=chartTemplate(d,h);
  const group=templateGroup(d,t,h,generators[k]);
  const seeds=planeSeeds(d,h.planes,group,11);
  assert.equal(seeds.labelled,1014);
  const all=[];
  for(const s of seeds.seeds){const m=compatiblePM(d,s),r=exactExtensions(m.found,29,2000000);
    assert(r.done);assert.equal(r.found.length,1);
    const expected=d.out.filter((_,j)=>!s.includes(j)).map(v=>d.D.flatMap((b,e)=>b.outside.includes(v)?[e]:[]).join(',')).sort();
    assert.deepEqual(r.found[0].map(j=>m.found[j].join(',')).sort(),expected);
    all.push({s,matchingNodes:m.nodes,candidates:r.n,pairs:r.edges,cliqueNodes:r.nodes,done:r.done,solutions:r.found.length});}
  const root=h.planes[0].filter(i=>h.planes.every(l=>l.includes(i)));assert.equal(root.length,1);
  const groups=new Map();for(let i=0;i<40;i++)if(!root.includes(i)){const key=h.planes.map(l=>+l.includes(i)).join('');if(!groups.has(key))groups.set(key,[]);groups.get(key).push(i);}
  assert.equal(groups.size,13);assert([...groups.values()].every(g=>g.length===3));
  const lines=h.planes.map(l=>[...groups.values()].flatMap((g,i)=>l.includes(g[0])?[i]:[]));
  for(const [bound,minimum] of [[2,8],[3,12]]) {
    assert.equal(smallBlocking(lines,bound,minimum-1).total,0);
    assert(smallBlocking(lines,bound,minimum).total>0);
  }
  results.push(all);
}
assert.deepEqual(results,receipt);
console.log(JSON.stringify(results.map(r=>r.reduce((n,s)=>n+s.cliqueNodes,0))));
