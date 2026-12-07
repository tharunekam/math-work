import {corridorCuts,releaseSets,perimeterCompletion} from './exact-release.mjs';
function seedGapGate(S,rows,missing) {
 const labels=rows.map(v=>v[0]),sections=[],lens=new Set();for(const ax of[1,2]){const by=3-ax,coords=[...new Set([0,S,...rows.flatMap(v=>[v[by],v[by]+v[by+2]])])].sort((a,b)=>a-b);for(const y of coords.slice(0,-1)){
   const seq=rows.map((v,i)=>[i,v]).filter(([,v])=>v[by]<=y&&y<v[by]+v[by+2]).sort((a,b)=>a[1][ax]-b[1][ax]).map(([i,v])=>[1n<<BigInt(i),v[ax],v[ax]+v[ax+2]]);const name=seq.map(x=>x.join(',')).join(';');if(!lens.has(name)){lens.add(name);sections.push(seq);}}}
 const b=labels.map((_,i)=>1n<<BigInt(i)),small=(1n<<BigInt(S+1))-1n;
 return function check(released){let d=1n;for(let k of[missing])d|=d<<BigInt(k)|d<<BigInt(k+1);for(let i=0;i<b.length;i++)if(released&b[i]){const k=labels[i];d=(d|d<<BigInt(k)|d<<BigInt(k+1))&small;}
  for(const seq of sections){let end=0;for(const [m,l,r]of seq){if(m&released)continue;const gap=l-end;if(gap&&!(d>>BigInt(gap)&1n))return false;end=r;}if(!(d>>BigInt(S-end)&1n))return false;}return true;};}

export function checkBudget(rows,missing,budget,cap=64000){
 const cuts=corridorCuts(376,rows,missing).cuts, acceptGap=seedGapGate(376,rows,missing),summary={budget,all:0,rejectedGaps:0,nodes:0,capped:[],answer:null};
 releaseSets(rows.length,cuts,budget,released=>{summary.all++;if(!acceptGap(released)){summary.rejectedGaps++;return;}const fixed=[],free=[missing];
 for(const [i,t] of rows.entries())if(released&(1n<<BigInt(i)))free.push(t[0]);else fixed.push(t);
 const q=perimeterCompletion(376,fixed,free,cap);summary.nodes+=q.nodes;if(q.answer)summary.answer=q.answer;if(q.limit)summary.capped.push(String(released));});return summary;}
