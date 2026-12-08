'use strict';
// Construct an optimal pair covering of order 6t+5 from a Steiner triple system on t groups.
function groupTriples(t){
  if(t===1)return [];
  if(t%6!==3)throw Error('Bose group count must be 3 mod 6');
  const q=t/3,inv=(q+1)/2,out=[];
  for(let x=0;x<q;x++)out.push([3*x,3*x+1,3*x+2]);
  for(let x=0;x<q;x++)for(let y=x+1;y<q;y++)for(let j=0;j<3;j++)
    out.push([3*x+j,3*y+j,3*(((x+y)*inv)%q)+(j+1)%3]);
  return out;
}
function blocks(t){
  const out=[[0,1,2],[0,1,3],[0,1,4],[2,3,4]],point=(g,i)=>5+6*g+i;
  for(let g=0;g<t;g++)for(let i=0;i<5;i++){
    out.push([i,point(g,5),point(g,i)]);
    for(let j=1;j<=2;j++)out.push([i,point(g,(i+j)%5),point(g,(i+5-j)%5)]);
  }
  for(const [a,b,c] of groupTriples(t))for(let x=0;x<6;x++)for(let y=0;y<6;y++)
    out.push([point(a,x),point(b,y),point(c,(x+y)%6)]);
  return out;
}
function check(t){
  const n=6*t+5,r=n-3,b=blocks(t),hits=new Uint8Array(n*n),seen=new Set();
  for(const row of b){
    if(new Set(row).size!==3||row.some(x=>x<0||x>=n))throw Error('bad block');
    const xs=row.slice().sort((a,b)=>a-b),k=xs.join(',');if(seen.has(k))throw Error('repeated block');
    seen.add(k);for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)hits[xs[i]*n+xs[j]]++;
  }
  let single=0,triple=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const x=hits[i*n+j];if(x===1)single++;else if(x===3&&i===0&&j===1)triple++;else throw Error('wrong excess');
  }
  const pairs=n*(n-1)/2,volume=n*(n-1)*(n-2)/6;
  if(triple!==1||b.length!==Math.ceil(pairs/3)||single!==pairs-1)throw Error('cover not optimal');
  return {groups:t,vertices:n,rank:r,forbidden:r+1,pairChecks:pairs,missing:b.length,extremalEdges:volume-b.length};
}
function run(){return [1,...Array.from({length:12},(_,i)=>6*i+3)].map(check)}
module.exports={blocks,groupTriples,check,run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
