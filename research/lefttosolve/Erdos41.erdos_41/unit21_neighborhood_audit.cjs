'use strict';
function audit(row){
  const seen=new Map(),fail=[];let energy=0,total=0;
  for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){
    const sum=row[i]+row[j]+row[k],older=seen.get(sum)||[];for(const triple of older)fail.push({sum,left:triple,right:[i,j,k]});
    energy+=older.length;older.push([i,j,k]);seen.set(sum,older);total++;}
  return {total,distinct:seen.size,energy,collisions:fail};
}
function scores(row,i,j,P=1,Q=1){
  const cap=k=>Math.floor(P*(k+1)**3/Q),n=row.length,L=row[i-1]+1-row[i];
  let H=j+1<n?row[j+1]-row[j]-1:cap(j)-row[j];
  for(let k=i;k<=j;k++)H=Math.min(H,cap(k)-row[k]);
  if(i<=0||i>j||j>=n||L>0||H<0)throw Error('invalid shift bounds');
  let groups=[[],[],[],[]],cost=new Uint32Array(H-L+1),inside=0;
  for(let x=0;x<n;x++)for(let y=x;y<n;y++)for(let z=y;z<n;z++){
    const r=Number(x>=i&&x<=j)+Number(y>=i&&y<=j)+Number(z>=i&&z<=j);
    groups[r].push(row[x]+row[y]+row[z]);}
  for(let list of groups){list.sort((a,b)=>a-b);for(let k=1,dup=0;k<list.length;k++){
    dup=list[k]===list[k-1]?dup+1:0;inside+=dup;}}
  cost.fill(inside);
  for(let r=1;r<4;r++)for(let s=0;s<r;s++){
    const d=r-s,v=groups[s];let lo=0,hi=0;
    for(const u of groups[r]){while(lo<v.length&&v[lo]<u+d*L)lo++;if(hi<lo)hi=lo;while(hi<v.length&&v[hi]<=u+d*H)hi++;
      for(let k=lo;k<hi;k++){let diff=v[k]-u;if(diff%d===0)cost[diff/d-L]++;}}}
  return {L,H,cost};
}
function move(row,i,j,t){return row.map((x,k)=>x+((k>=i&&k<=j)?t:0));}
function price(row){const gcd=(x,y)=>y?gcd(y,x%y):x;let p=0,q=1;
  for(let i=0;i<row.length;i++)if(row[i]*q>p*(i+1)**3){p=row[i];q=(i+1)**3;}let g=gcd(p,q);return[p/g,q/g];}
function escape(row,P=2,Q=1){
  let best=null,all=0,legal=0,winners=[];
  for(let i=1;i<row.length;i++)for(let j=i;j<row.length;j++){
    const z=scores(row,i,j,P,Q);all+=z.H-z.L;
    for(let t=z.L;t<=z.H;t++)if(t&&z.cost[t-z.L]===0){legal++;let a=move(row,i,j,t),v=price(a);
      if(best&&v[0]*best[1]>best[0]*v[1])continue;
      if(!best||v[0]*best[1]<best[0]*v[1]){best=v;winners=[];}
      winners.push({i,j,t,row:a,audit:audit(a)});}}
  return {row,price:price(row),cap:[P,Q],tested:all,alternateB3Rows:legal,escapePrice:best,winners};
}
function insert(old){
  const n=old.length+1;let best=Infinity,ways=[],trials=0;
  for(let k=1;k<n;k++){
    if(old.some((x,j)=>x>(j+1+(j>=k?1:0))**3))continue;
    const lo=old[k-1]+1,hi=Math.min((k+1)**3,k===n-1?n**3:old[k]-1);if(lo>hi)continue;
    const a=old.slice(0,k).concat(lo,old.slice(k)),z=scores(a,k,k);
    if(z.L!==0||z.H!==hi-lo)throw Error('insertion range mismatch');trials+=hi-lo+1;
    for(let t=0;t<=z.H;t++){let e=z.cost[t];if(e<best){best=e;ways=[];}
      if(e===best)ways.push({k,x:lo+t});}}
  return {best,ways,trials};
}
function basin(start,T,cap){
  let q=[start],seen=new Set([start.join(',')]),processed=0,tested=0,appended=0,min=Infinity,winner=null,valid=[];
  while(q.length&&processed<cap){const a=q.pop();processed++;let score=audit(a).energy;if(score>T)throw Error('state exceeds cost budget');
    if(!score&&a.join(',')!==start.join(','))valid.push(a);
    if(score<=min){const x=insert(a);appended+=x.trials;if(x.best<min){min=x.best;let w=x.ways[0];winner=a.slice(0,w.k).concat(w.x,a.slice(w.k));}}
    if(!min)break;
    for(let i=1;i<a.length;i++)for(let j=i;j<a.length;j++){const z=scores(a,i,j);tested+=z.H-z.L;
      for(let t=z.L;t<=z.H;t++)if(t&&z.cost[t-z.L]<=T){let b=move(a,i,j,t),s=b.join(',');if(!seen.has(s)){seen.add(s);q.push(b);}}}}
  return {start,T,cap,processed,seen:seen.size,pending:q.length,closed:!q.length,segmentMoves:tested,insertions:appended,min,winner,audit:audit(winner),additionalB3Rows:valid};
}
if(typeof module!=='undefined'&&require.main===module){const [mode,p,q,row]=process.argv.slice(2),a=row.split(',').map(Number);
  console.log(JSON.stringify(mode==='basin'?basin(a,+p,+q):escape(a,+p,+q),null,2));}
if(typeof module!=='undefined')module.exports={audit,scores,move,price,escape,insert,basin};