import {readFileSync,writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
export function buildPairGraph(A,base,peers,ledgers) {
 const n=peers.length,ids=peers.map(r=>r[0]),idx=new Map(ids.map((p,i)=>[p,i])),rows=Array.from({length:n},()=>Array(n).fill(null)),seen=new Set();
 for(const block of ledgers)for(const [x,y,end,forced,signs] of block.pairs){
  const i=idx.get(x),j=idx.get(y),k=i*n+j;if(i===undefined||j===undefined||i>=j||seen.has(k))throw Error('Invalid or duplicate pair');seen.add(k);
  if(!end){const points=forced.map(q=>idx.get(q));if(points.some(t=>t===undefined))throw Error('Unindexed required optional point');
   rows[i][j]=rows[j][i]={points,signs};}
 }
 if(seen.size!==n*(n-1)/2)throw Error('Incomplete optional-pair archive');
 return {A,n,base,ids,idx,rows};
}
export function closeSixFlatOption(graph,initial,allowed,original) {
 const {A,base,ids,n,rows}=graph,R=base.slice(),used=new Uint8Array(n),index=[],freq=new Uint8Array(2187),signed=new Map(original),long=new Set(),lits=new Set(),queue=[...initial];
 for(const [d,t]of original)if(t){long.add(d);long.add(A.rep[t]);}
 for(let i=1;i<R.length;i++)for(let j=0;j<i;j++)freq[A.axis(R[i],R[j])]++;
 function sign(code){if(lits.has(code))return true;lits.add(code);const d=Math.floor(code/2187),t=code%2187,axes=[d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]];
  if(t&&signed.get(A.rep[t])===0||!t&&long.has(d))return false;
  for(const e of axes)if(signed.has(e)&&signed.get(e)!==t)return false;for(const e of axes){signed.set(e,t);if(t)long.add(e);}if(t)long.add(A.rep[t]);return true;}
 let end=null;
 for(let pos=0;pos<queue.length&&!end;pos++){
  const i=queue[pos];if(used[i])continue;if(allowed&&!allowed[i]){end=['forbidden-member',ids[i]];break;}const p=ids[i];if(R.length>=27){end=['capacity'];break;}
  for(const x of R)if(++freq[A.axis(p,x)]>3){end=['four-equal-differences',A.axis(p,x)];break;}if(end)break;
  for(const j of index){const edge=rows[i][j];if(!edge){end=['incompatible-pair',p,ids[j]];break;}for(const t of edge.signs)if(!sign(t)){end=['contradictory-assignments',t];break;}if(end)break;for(const z of edge.points)if(!used[z])queue.push(z);}
  if(!end){index.push(i);used[i]=1;R.push(p);}
 }
 return {end,index,used,points:R,signs:signed,freq,lits};
}
export function pruneSixFlatPairs(graph,original,maxRounds=15) {
 const {n,ids,rows}=graph,history=[];
 function colorBound(ns,stop,degree){
  const order=ns.sort((a,b)=>degree[b]-degree[a]||a-b),colors=[];
  for(const v of order){let c=0;while(c<colors.length&&colors[c].some(w=>rows[v][w]))c++;if(c===colors.length){colors.push([]);if(colors.length>=stop)return stop;}colors[c].push(v);}
  return colors.length;
 }
 for(let round=0;round<maxRounds;round++){
  const degree=rows.map(a=>a.reduce((s,e)=>s+Number(!!e),0)),removed=[],strengthened=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(rows[i][j]){
   const v=closeSixFlatOption(graph,[i,j],null,original);
   if(v.end){removed.push({i,j,reason:v.end});continue;}
   const ext=v.index.filter(k=>k!==i&&k!==j).sort((a,b)=>a-b),prior=rows[i][j].points.slice().sort((a,b)=>a-b);
   if(prior.join()!==ext.join())strengthened.push([i,j,ext]);
   const extra=[];for(let k=0;k<n;k++)if(!v.used[k]&&v.index.every(p=>rows[k][p]))extra.push(k);
   const need=18-v.index.length;
   if(extra.length<need){removed.push({i,j,reason:['insufficient-joint-neighbors',extra.length,need]});continue;}
   if(need>0){const colors=colorBound(extra,need,degree);if(colors<need)removed.push({i,j,reason:['color-bound',colors,need]});}
  }
  for(const [i,j,points]of strengthened)rows[i][j]=rows[j][i]={...rows[i][j],points};
  for(const {i,j}of removed)rows[i][j]=rows[j][i]=null;
  history.push({removed:removed.map(({i,j,reason})=>[ids[i],ids[j],reason]),strengthened:strengthened.map(([i,j,o])=>[ids[i],ids[j],o.map(k=>ids[k])])});
  if(!removed.length&&!strengthened.length)break;
 }
 const live=ids.filter((p,i)=>rows[i].some(Boolean));return {history,live,edges:rows.reduce((v,r)=>v+r.filter(Boolean).length,0)/2};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [dir,out]=process.argv.slice(2);if(!out)throw Error('Expected SIX_FLAT_STUDY_DIR OUTPUT');const read=n=>JSON.parse(readFileSync(join(dir,n))),e=literalSpecimen323(),p=read('sixflat-point-domain-1.json').results.filter(r=>!r[1]),chunks=[];for(let i=0;i<249;i+=8)chunks.push(read('sixflat-pairs-'+i+'.json'));const g=buildPairGraph(e.A,e.B,p,chunks),r=pruneSixFlatPairs(g,e.orig);writeFileSync(out,JSON.stringify(r)+'\n');}
