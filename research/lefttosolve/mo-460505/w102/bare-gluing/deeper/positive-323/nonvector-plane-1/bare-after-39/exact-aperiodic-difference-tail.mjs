import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {literalSpecimen323} from './periodic-vector-rosters.mjs';
export function completeDifferenceTail(A,R,budget=10000000){
 const {axis}=A,N=2187,base=new Uint8Array(N),S=new Set(R),k=27-R.length;
 if(k<1||k>6)throw Error('Expected a tail of size one to six');
 for(let i=1;i<R.length;i++)for(let j=0;j<i;j++)base[axis(R[i],R[j])]++;
 const need=[];for(let d=1;d<N;d++){if(base[d]>3)return {status:'EXCLUDED',overfull:d};if(base[d]===2)need.push(d);}
 const critical=new Set(need),cand=[];
 for(let x=0;x<N;x++)if(!S.has(x)){
   const ds=R.map(s=>axis(s,x)),m=new Map(),hits=new Set();let possible=true;
   for(const d of ds){const v=1+(m.get(d)||0);m.set(d,v);if(base[d]+v>3){possible=false;break;}if(critical.has(d))hits.add(d);}
   if(possible)cand.push({x,ds,hits:[...hits]});
 }
 cand.sort((a,b)=>b.hits.length-a.hits.length||a.x-b.x);
 const maxBetween=k*(k-1)/2,rawMax=maxBetween+cand.slice(0,k).reduce((n,r)=>n+r.hits.length,0),freq=base.slice(),fixed=[],covered=new Uint8Array(N),survivors=[];let visited=0,tested=0,stopped=false;
 function dfs(at,coveredCount){
   if(stopped)return;const left=k-fixed.length;
   if(!left){
     tested++;if(freq.some(n=>n===2))return;survivors.push(fixed.map(i=>cand[i].x));return;
   }
   for(let i=at;i<=cand.length-left;i++){
     const row=cand[i];if(coveredCount+left*row.hits.length+maxBetween<need.length)break;
     if(++visited>budget){stopped=true;return;}
     const ds=[...row.ds,...fixed.map(j=>axis(row.x,cand[j].x))];let ok=true;
     for(const d of ds)if(++freq[d]>3)ok=false;
     let more=0;for(const d of row.hits)if(!covered[d]++)more++;
     if(ok){fixed.push(i);dfs(i+1,coveredCount+more);fixed.pop();}
     for(const d of row.hits)covered[d]--;for(const d of ds)freq[d]--;
     if(stopped)return;
   }
 }
 if(rawMax>=need.length)dfs(0,0);
 return {status:stopped?'BUDGET':survivors.length?'OPEN':'EXCLUDED',mandatory:[...R],tail:k,required_double_directions:need,available_individuals:cand.length,
   maximum_pair_repairs:rawMax,individual_gain_histogram:cand.reduce((a,r)=>(a[r.hits.length]=(a[r.hits.length]||0)+1,a),{}),tested_states:visited,full_tail_states:tested,
   surviving_point_sets:survivors};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [grids,sum,limit,out]=process.argv.slice(2),x=JSON.parse(readFileSync(grids)),e=literalSpecimen323(),t=Number(sum),n=Number(limit),r=x.results.flatMap(g=>g.checked).find(row=>row.t===t);
 if(!out||!r||r.terminal||!Number.isSafeInteger(n)||n<1)throw Error('Expected GRID_LEDGER SIGNED_SUM STATE_BUDGET OUTPUT');
 const q=completeDifferenceTail(e.A,r.points,n);writeFileSync(out,JSON.stringify({sample:323,marked_hull_seed:x.seed,grid_sum:t,...q})+'\n');
}
