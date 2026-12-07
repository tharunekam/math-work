import fs from 'node:fs';
import {fileURLToPath} from 'node:url';
const read=name=>fs.readFileSync(fileURLToPath(new URL(name,import.meta.url)),'utf8');
const rows=read('../models.tsv').trim().split(/\r?\n/).map(line=>line.split(/\s+/));
const frozen=JSON.parse(read('residual-singleton-link-certificates.json'));
function leafCheck(rows, frozen){
const ids=n=>Array.from({length:n},(_,i)=>i);
const cuts=(xs,n)=>!n?[[]]:xs.flatMap((x,i)=>cuts(xs.slice(i+1),n-1).map(v=>[x,...v]));
function order(xs,cb){let p=xs.slice();function loop(j){if(j===p.length)return cb(p);for(let i=j;i<p.length;i++){[p[j],p[i]]=[p[i],p[j]];if(loop(j+1))return true;[p[j],p[i]]=[p[i],p[j]];}return false;}return loop(0);}
function matrix(w){let n=(1+Math.sqrt(1+8*w.length))/2,M=ids(n).map(()=>ids(n).map(()=>-1)),i=0;for(const [a,b] of cuts(ids(n),2))M[a][b]=M[b][a]=+w[i++];return M;}
function norm(w){const a=new Map;return Array.from(w,c=>{if(!a.has(c))a.set(c,a.size);return a.get(c);}).join('');}
const small=rows.filter(r=>r[1]==='F'&&+r[2]<=5);
const get=(M,vs)=>cuts(vs,2).map(([a,b])=>M[a][b]).join('');
const canon=(M,vs)=>{let k;order(vs,p=>{const w=norm(get(M,p));if(k===undefined||w<k)k=w;return false;});return k;};
const patterns=new Map(small.map(([id,tag,n,w])=>[n+':'+norm(w),{id:+id,w}]));
const kept=Object.fromEntries([6,7].map(n=>[n,new Set(frozen.filter(q=>q.size===n).map(q=>canon(matrix(rows[q.id][3]),ids(n))))]));
function embedding(M,vs){let result;order(vs,sites=>{const w=get(M,sites),p=patterns.get(vs.length+':'+norm(w));if(!p)return false;let colours=Array(4).fill(-1);for(let i=0;i<w.length;i++)colours[+p.w[i]]=+w[i];let spare=ids(5).filter(v=>!colours.includes(v));colours=colours.map(c=>c<0?spare.shift():c);result={tag:'F',id:p.id,sites:[...sites],colours};return true;});return result;}
function failure(M,sites){for(const len of [4,5,6,7,8])for(const vs of cuts(sites,len)){let w=get(M,vs),cl=new Set(w);
if(len<=5&&cl.size<=4){let hit=embedding(M,vs);if(hit)return hit;}
if(len===5){for(const [a,b] of cuts(vs,2)){const rest=vs.filter(x=>x!==a&&x!==b);if(rest.every(j=>M[a][j]===M[a][rest[0]]&&M[b][j]===M[b][rest[0]]))return {tag:'circle',poles:[a,b],sites:rest};}}
if(len>=6&&!cl.has('4')){const shape=canon(M,vs);if(len===8||!kept[len].has(shape))return {tag:'residual',sites:vs,canonical:shape};}
}return null;}
function extended(root,stars,link){const m=matrix(root),k=m.length,N=k+stars.length;const a=ids(N).map(i=>ids(N).map(j=>m[i]?.[j]??-1));for(let t=0;t<stars.length;t++)for(let i=0;i<k;i++)a[i][k+t]=a[k+t][i]=+stars[t][i];if(stars.length>1)a[k][k+1]=a[k+1][k]=link;return a;}
const out=[];
for(const source of frozen){const root=rows[source.id][3],M=matrix(root),n=M.length,vs=ids(n),raw=new Map;
for(const target of frozen.filter(s=>s.size===n)){
const Q=matrix(rows[target.id][3]);for(const missing of vs)for(const added of vs){
const fixed=vs.filter(s=>s!==missing),pool=vs.filter(s=>s!==added);
order(pool,p=>{let map=Array(4).fill(-1),taken=new Set;
for(const [a,b] of cuts(ids(n-1),2)){const old=M[fixed[a]][fixed[b]],label=Q[p[a]][p[b]];if(map[label]>=0){if(map[label]!==old)return false;}else{if(taken.has(old))return false;map[label]=old;taken.add(old);}}
const unused=ids(4).filter(c=>!taken.has(c)),absent=ids(4).filter(c=>map[c]<0);
order(unused,z=>{let full=map.slice();absent.forEach((v,i)=>full[v]=z[i]);let w=vs.map(i=>i===missing?4:full[Q[added][p[fixed.indexOf(i)]]]).join('');if(!raw.has(w))raw.set(w,{target:target.id,missing,added,site:vs.map(i=>i===missing?added:p[fixed.indexOf(i)]),colour:full});return false;});return false;});}}
let singles=[],links=[];
for(const [word,transport] of [...raw].sort((a,b)=>a[0].localeCompare(b[0]))){const a=extended(root,[word]);let forbidden=failure(a,ids(n+1));if(source.stars.includes(word)!==!forbidden)throw Error('single disagrees '+source.id+' '+word);singles.push({word,transport,forbidden});}
if(!source.stars.every(w=>raw.has(w)))throw Error('missing true raw star');
for(const [i,j,mask] of source.pairs||[])for(let c=0;c<5;c++){const a=extended(root,[source.stars[i],source.stars[j]],c);const forbidden=failure(a,ids(n+2));if(Boolean(mask>>c&1)!==!forbidden)throw Error('pair disagrees '+source.id+' '+[i,j,c]);if(forbidden)links.push({i,j,c,forbidden});}
out.push({id:source.id,singles,links});
}return out;
}
console.log(JSON.stringify(leafCheck(rows,frozen)));
