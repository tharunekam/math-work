'use strict';
module.exports = function AP(src) {
 const db=src.trim().split('\n').slice(1).map(t=>t.trim().split(/\s+/).map(Number).slice(0,-1)),N=278;
 if(db.length!==21602)throw Error('original');const edges=db.filter(a=>a[0]>0).map(a=>a.map(x=>x-1)),E=edges.length; if(E!==2279)throw Error('edge table');
 const cells=Array.from({length:N},()=>[]),pairs=Array.from({length:N},()=>[]),forms=Array.from({length:N*N},()=>[]),start=[];
 for(let i=0;i<E;i++)for(let v of edges[i])cells[v].push(i);
 for(const c of db)if(c[0]<0){const a=c.map(v=>-v-1);if(a.length===1)start.push(a[0]);else if(a.length===2){pairs[a[0]].push(a[1]);pairs[a[1]].push(a[0]);}else{if(a.length!==3)throw Error('negative row');for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!=j)forms[a[i]*N+a[j]].push(a[3-i-j])}}
 return (guard,limit,policy='forward')=>{
  const clock=Date.now(),width=Uint8Array.from(edges,a=>a.length),hits=new Uint8Array(E),free=new Uint8Array(N).fill(1),rd=new Uint8Array(N),trail=[],reds=[],order=Array.from({length:E},(_,i)=>i),tape=[],activePath=[],splitDone=[];let nodes=0,conflicts=0,forced=0,branch=0,partial=null;
  function drop(x){if(!free[x])return;free[x]=0;trail.push(x);for(let e of cells[x])width[e]--}
  function add(x){if(!free[x])return false;for(const e of cells[x])hits[e]++;drop(x);for(let y of pairs[x])drop(y);for(let z of reds){for(let y of forms[x*N+z])drop(y)}rd[x]=1;reds.push(x);return true}
  function undo(r,b){while(reds.length>r){let x=reds.pop();rd[x]=0;for(let e of cells[x])hits[e]--}while(trail.length>b){let x=trail.pop();free[x]=1;for(let e of cells[x])width[e]++}}
  for(let v of start)drop(v);for(let l of guard)if(l<0)drop(-l-1);for(let l of guard)if(l>0&&!add(l-1))return {kind:'initial-conflict',ms:Date.now()-clock};
  if(policy==='reverse')order.reverse();
  if(policy==='lookahead'){
   let scores=new Int32Array(N);for(let v=0;v<N;v++)if(free[v]){let r=reds.length,b=trail.length;add(v);let s=0;for(let i=0;i<E;i++)if(!hits[i]&&width[i]<=3)s+=[32768,256,16,1][width[i]];scores[v]=s;undo(r,b)}
   const key=edges.map(e=>{let a=e.filter(v=>free[v]);return a.length?[0,Math.min(...a.map(v=>scores[v])),a.reduce((z,v)=>z+scores[v],0)/a.length]:[1,0,0]});
   order.sort((a,b)=>key[a][0]-key[b][0]||key[b][1]-key[a][1]||key[b][2]-key[a][2]||b-a);
  }
  function visit(depth) {
   if(nodes++>=limit){partial=activePath.map(x=>x.slice());return 2}
   let best=18,e=-1;for(let j=0;j<E;j++){let i=order[j];if(hits[i])continue;const w=width[i];if(w<best){e=i;best=w;if(!w)break}}
   if(e<0){const pos=new Set(reds.map(x=>x+1));if(!db.every(c=>c.some(l=>pos.has(Math.abs(l))===(l>0))))throw Error('model'); return 1;}
   tape.push(e+1);if(!best){conflicts++;return 0}if(best===1)forced++;else branch++;
   let base=trail.length,r0=reds.length;const g0=tape.length;
   let k=0;for(const x of edges[e])if(free[x]){
    let bo=trail.length;const off=tape.length;add(x);if(best>1)activePath.push([e+1,x+1,k,best]);const res=visit(depth+(best>1?1:0));if(best>1)activePath.pop();
    if(res)return res;
    if(depth<=1&&best>1)splitDone.push({depth,edge:e+1,x:x+1,k,n:best,start:off,end:tape.length});
    undo(r0,bo);drop(x);k++;
   }if(k!==best)throw Error('width');undo(r0,base);return 0;
  }
  const res=visit(0);return {kind:['UNSAT','SAT','partial'][res],ms:Date.now()-clock,nodes:tape.length,conflicts,forced,branch,initial_guard:guard,policy,partial,cuts:splitDone,tape,model:res===1?reds.map(x=>x+1):null};
 };
};
