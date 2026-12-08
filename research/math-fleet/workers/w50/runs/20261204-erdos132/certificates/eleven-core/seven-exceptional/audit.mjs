// Exact independent replay of the two exceptional seven-point roots.
// Usage: node audit.mjs <W50 run directory> > verdict.json
import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import crypto from 'node:crypto';
const run=process.argv[2];
if (!run) throw new Error('W50 run directory required');
const source=fs.readFileSync(path.join(run,'certificates/models.tsv'),'utf8');
const folder=path.join(run,'certificates/eleven-core/exceptional-lean');
const grades=[], origins={};
for (const name of fs.readdirSync(folder).sort().filter(n=>/^ExceptionalGram(?:Page[0-9]+|Circle)\.lean$/.test(n))) {
  const body=fs.readFileSync(path.join(folder,name),'utf8');
  origins[name]=crypto.createHash('sha256').update(body).digest('hex');
  for (const m of body.matchAll(/def raw(\d+) : Certificate := \{word:=(\d+)/g)) {
    const arity=body.match(new RegExp('theorem gram'+m[1]+' : checked 5 (\\d+) '));
    assert(arity);
    grades.push([Number(m[1]),Number(m[2]),Number(arity[1])]);
  }
}
assert.equal(grades.length,98);
const classify=(data,marginal)=>{const pos=(n,a,b)=>a*(2*n-a-1)/2+b-a-1;const perms=xs=>xs.length?xs.flatMap((x,i)=>perms(xs.filter((_,j)=>j!==i)).map(p=>[x,...p])):[[]];const indices=perms([0,1,2,3,4,5,6]);const h=(xs)=>{let memory=[-1,-1,-1,-1,-1],n=0,word=0;for(const c of xs){if(memory[c]===-1)memory[c]=n++;word=word*4+memory[c]}return word};const permEdges=indices.map(ids=>{const r=[];for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)r.push(pos(7,Math.min(ids[i],ids[j]),Math.max(ids[i],ids[j])));return r});const dict=new Map();for(const line of data.trim().split('\n')){const [id,typ,n,w]=line.split(' ');if(n!=='7'||typ!=='K')continue;const word=[...w].map(Number);for(const edges of permEdges)dict.set(h(edges.map(e=>word[e])),+id)}const lines={};for(const [id,tab]of Object.entries(marginal)){const orig=data.split('\n').find(x=>x.startsWith(id+' ')).split(' ')[3];const out=[];for(const [m,t]of tab.survivor){let v=[];for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){const exterior=i===m?j:j===m?i:-1;v.push(exterior===-1?+orig[pos(7,i,j)]:(t>>(2*(exterior-(exterior>m?1:0))))&3)}const retained=dict.get(h(v));if(retained)out.push([m,t,retained]);}lines[id]=out;}return lines};
const exclusions=(rows)=>{const pos=(n,a,b)=>a*(2*n-a-1)/2+b-a-1; const perms=(xs)=>xs.length?xs.flatMap((x,i)=>perms(xs.filter((_,j)=>j!==i)).map(p=>[x,...p])):[[]]; const can=(v)=>{let ret=0,n=0,seen=[-1,-1,-1,-1,-1];for(const c of v){if(seen[c]===-1)seen[c]=n++;ret=5*ret+seen[c]}return ret};const leaves=new Map(); const five=perms([0,1,2,3,4]); const F=(n,word)=>{let tab=Array.from({length:n},()=>Array(n).fill(0));for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)tab[i][j]=tab[j][i]=Number((BigInt(word)>>BigInt(3*pos(n,i,j)))&7n);return tab}; const encoding=(graph,ids)=>{let r=[];for(let i=0;i<ids.length;i++)for(let j=i+1;j<ids.length;j++)r.push(graph[ids[i]][ids[j]]);return can(r)};for(const [id,w,k] of rows){const graph=F(5,w);for(const f of five)leaves.set(encoding(graph,f),id)};const out={};for(const [id,w]of [[5471,'2450319936653099008'],[5483,'1157461476332840000']]){const graph=F(8,0);let g=F(7,w);for(let i=0;i<7;i++)for(let j=0;j<7;j++)graph[i][j]=g[i][j]; const subs=[];for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)for(let c=b+1;c<7;c++)for(let d=c+1;d<7;d++)subs.push([a,b,c,d,7]);let ret=[],cnt={};for(let m=0;m<7;m++)for(let t=0;t<4096;t++){let j=0;for(let i=0;i<7;i++){graph[i][7]=graph[7][i]=i===m?4:(t>>(2*j++))&3}let leaf=0; for(const S of subs){leaf=leaves.get(encoding(graph,S)); if(leaf)break}if(!leaf)ret.push([m,t]);else cnt[leaf]=(cnt[leaf]||0)+1}out[id]={survivor:ret,counts:cnt}}return out};
const signature=(tsv)=>{const mod=1000003,pos=(a,b)=>{if(a>b)[a,b]=[b,a];return a*(13-a)/2+b-a-1};const E=Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>pos(i,j)));const table=L=>Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>i===j?0:L[E[i][j]]));const pow=x=>((x*x)%mod*x)%mod;const score=G=>{let mark=G.map((a,i)=>a.reduce((s,v,j)=>s+(i===j?0:1<<(3*v)),0));let b=0;for(let i=0;i<7;i++)for(let j=i+1;j<7;j++){const u=mark[i],v=mark[j];b+=2*pow(((u+v+1)**2+(G[i][j]+1)*(u*v+1))%mod)}return mark.reduce((s,x)=>s+pow(x),0)%mod*mod+b%mod};function ps(xs){return xs.length?xs.flatMap(x=>ps(xs.filter(y=>x!==y)).map(p=>[x,...p])):[[]]};const pals=ps([0,1,2,3]);let scores=new Set(),byId={},word={};for(const l of tsv.trim().split('\n')){const [id,k,n,w]=l.split(' ');if(k!=='K'||n!=='7')continue;word[id]=[...w].map(Number);byId[id]=[...new Set(pals.map(p=>score(table(word[id].map(i=>p[i])))))];for(const c of byId[id])scores.add(c)}const accepted={};for(const id of [5471,5483]){const old=table(word[id]);let M=[];for(let m=0;m<7;m++){let row=[];const G=old.map(x=>x.slice());for(let t=0;t<4096;t++){let j=0;for(let v=0;v<7;v++)if(v!==m){G[v][m]=G[m][v]=(t>>(2*j++))&3;}let v=score(G);if(scores.has(v))row.push([t,Object.keys(byId).filter(i=>byId[i].includes(v)).map(Number)])}M.push(row)}accepted[id]=M}return {scores:[...scores].sort((a,b)=>a-b),byId,accepted}};
const reduced=classify(source,exclusions(grades));
const result=signature(source);
assert.equal(result.scores.length,764);
assert.equal(reduced[5471].length,18);
assert.equal(reduced[5483].length,7);
assert(reduced[5471].every(row=>[5474,5480].includes(row[2])));
assert(reduced[5483].every((row,m)=>row[0]===m&&row[1]===4095&&row[2]===5494));
assert.deepEqual(result.accepted[5483].map(row=>row.length),[2,2,2,2,2,2,2]);
assert.deepEqual(result.accepted[5471].map(row=>row.length),[14,8,8,8,8,8,8]);
console.log(JSON.stringify({catalogue_model_sha256:crypto.createHash('sha256').update(source).digest('hex'),gram_source_sha256:origins,orders:[5471,5483],survivors:reduced,score_count:result.scores.length,score_candidates:result.accepted},null,2));
