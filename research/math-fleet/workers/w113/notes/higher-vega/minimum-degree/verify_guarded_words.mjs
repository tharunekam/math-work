import assert from 'node:assert/strict';
const T=60;
let state=113;
function random(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;}
const sum=a=>a.reduce((u,v)=>u+v,0);
function legal(c,b,i){return c[(i+1)%3]-c[(i+2)%3]>=b[i];}
function closure(V,b,seeds){
  const p=[0,b[0]+b[1],b[1]],B=Math.abs(sum(b));
  const L=V.map(()=>new Set());
  for(let i=0;i<3;i++)for(const x of seeds[i])for(let j=0;j<3;j++){
    let h=x+p[j]-p[i];
    if(B){h=((h%B)+B)%B;for(;h<=V[j];h+=B)L[j].add(h);}
    else if(h>=0&&h<=V[j])L[j].add(h);
  }
  return L.map(s=>[...s].sort((a,b)=>a-b));
}
let hosts=0, events=0, ties=0, triple=0, zeroPeriod=0, changed=0,maxRatio=0;
for(let caseId=0;caseId<320;caseId++){
  const A=Array.from({length:4+random(7)},()=>Array.from({length:3},()=>random(7)));
  if(caseId%5===0)for(const v of A){v[1]=v[2]=v[0]=1+random(6);}
  const V=[0,0,0],b=[Infinity,Infinity,Infinity];
  for(const v of A){
    const end=V.map((x,i)=>x+v[i]);
    for(let i=0;i<3;i++)if(v[i]){
      const k=(i+1)%3,j=(i+2)%3;
      b[i]=Math.min(b[i],V[k]-V[j],end[k]-end[j]);
    }
    V.splice(0,3,...end);
  }
  if(V.includes(0))continue;
  const gap=3+random(6),seeds=V.map(v=>{const s=new Set([0,v]);for(let j=0;j<=v;j+=gap)s.add(j);return [...s];});
  const levels=closure(V,b,seeds),hit=new Map();
  const H=levels.map(()=>[]),old=[0,0,0];
  for(let l=0;l<A.length;l++){
    for(let i=0;i<3;i++)for(let k=1;k<levels[i].length;k++){
      const z=levels[i][k],v=A[l][i];
      if(z<=old[i]||z>old[i]+v)continue;
      const t=l*T+(z-old[i])*T/v;assert(Number.isInteger(t));
      if(!hit.has(t))hit.set(t,[]);
      hit.get(t).push({i,d:z-levels[i][k-1],k});
    }
    for(let j=0;j<3;j++)old[j]+=A[l][j];
  }
  const prefix=[0,0,0];let N=0;
  for(const t of [...hit.keys()].sort((a,b)=>a-b)){
    let batch=hit.get(t);assert(batch.every(s=>legal(prefix,b,s.i)));
    if(batch.length===2){ties++;if((batch[0].i+2)%3!==batch[1].i)batch.reverse();}
    if(batch.length===3){
      triple++;const i=batch.reduce((a,v)=>v.d<a.d?v:a).i;
      batch=[i,(i+2)%3,(i+1)%3].map(v=>batch.find(q=>q.i===v));
    }
    for(const s of batch){assert(legal(prefix,b,s.i));prefix[s.i]+=s.d;H[s.i][s.k]=N++;events++;}
  }
  assert.deepEqual(prefix,V);
  const seen=Array(N).fill(0),coord=[0,0,0],ptr=[1,1,1];let twice=0;
  for(const v of A)for(let a=0;a<T;a++){
    const q=[];
    for(let i=0;i<3;i++)if(v[i]){
      while(coord[i]>=T*levels[i][ptr[i]])ptr[i]++;
      const rank=H[i][ptr[i]];
      for(let j=rank+1;j<N;j++)twice+=2*v[i]*seen[j];
      q.push([rank,v[i]]);
      coord[i]+=v[i];assert(coord[i]<=T*levels[i][ptr[i]]);
    }
    for(let i=0;i<q.length;i++){
      for(let j=0;j<i;j++)twice+=q[i][1]*q[j][1];
      seen[q[i][0]]+=q[i][1];
    }
  }
  const mesh=Math.max(...levels.flatMap(a=>a.slice(1).map((v,i)=>v-a[i])));
  assert(twice<=4*T*T*mesh*sum(V));
  if(twice)changed++; if(sum(b)===0)zeroPeriod++;
  maxRatio=Math.max(maxRatio,twice/(4*T*T*mesh*sum(V)));hosts++;
}
let fulls=0;const lengthHistogram=Array(8).fill(0);
for(let x=0;x<=15;x++)for(let y=0;y<=15;y++)for(let z=0;z<=15;z++){
  const m=[x,y,z],end=[...m],start=m.map(a=>0-a);if(!sum(m))continue;
  const one=(a,i,d)=>{assert(legal(a,[0,0,0],i));a[i]+=d;};
  const path=[];function go(a,i,h,save){if(h!==a[i]){const d=h-a[i];one(a,i,d);save.push([i,d]);}}
  let cur=[...start],M=Math.max(...cur),lo=Math.min(...end),j=cur.indexOf(M);
  go(cur,(j+2)%3,M,path);go(cur,(j+1)%3,M,path);
  for(const i of [0,2,1])go(cur,i,lo,path);
  let back=[...end],stop=[];j=back.indexOf(lo);
  go(back,(j+1)%3,lo,stop);go(back,(j+2)%3,lo,stop);
  for(const [i,d] of stop.reverse()){one(cur,i,-d);path.push([i,-d]);}
  assert.deepEqual(cur,end);assert(path.every(t=>t[1]>0));lengthHistogram[path.length]++;fulls++;
}
assert(ties>0&&triple>0&&zeroPeriod>0&&changed>0&&lengthHistogram[7]>0);
console.log(JSON.stringify({wordPaths:hosts,legalSteps:events,twoWayTies:ties,threeWayTies:triple,zeroPeriodPaths:zeroPeriod,
  nonzeroPhysicalEdits:changed,physicalEditBoundChecked:hosts,fullColumns:fulls,positiveStepCounts:lengthHistogram}));
