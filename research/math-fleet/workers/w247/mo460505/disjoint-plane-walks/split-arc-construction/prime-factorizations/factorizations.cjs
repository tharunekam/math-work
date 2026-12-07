// Classify K14 one-factorizations with an element of order seven and their order-three subgroups.
const id=Array.from({length:14},(_,i)=>i);
const compose=(a,b)=>b.map(i=>a[i]);
function inverse(a){const b=[];a.forEach((v,i)=>b[v]=i);return b;}
function match(xs){if(!xs.length)return [[]];const [v,...rem]=xs;return rem.flatMap(w=>match(rem.filter(x=>x!==w)).map(t=>[[v,w],...t]));}
function isoms(A,B,first=false,types=null){
 const results=[];
 function close(f){
  const g=Array(13).fill(-1),used=new Set(f.filter(i=>i!==-1));
  let changed=true;while(changed){
   changed=false;
   for(let i=0;i<14;i++)if(f[i]!==-1)for(let j=0;j<i;j++)if(f[j]!==-1){
    let c=A.color[i][j],v=B.color[f[i]][f[j]];
    if(g[c]===-1){if(g.includes(v))return;g[c]=v;changed=true;}else if(g[c]!==v)return;
   }
   for(let i=0;i<14;i++)if(f[i]!==-1)for(let c=0;c<13;c++)if(g[c]!==-1){
    let j=A.partner[i][c],v=B.partner[f[i]][g[c]];
    if(f[j]===-1){if(used.has(v))return;used.add(v);f[j]=v;changed=true;}else if(f[j]!==v)return;
   }
  }
  const j=f.indexOf(-1);if(j===-1){results.push(f);return;}
  for(let v=0;v<14;v++)if(!used.has(v)&&(!types||types[j]===types[v])){const h=[...f];h[j]=v;close(h);if(first&&results.length)return;}
 }
 close(Array(14).fill(-1));return results;
}
function factorTables(factors) {
 const color=Array.from({length:14},()=>[]),partner=Array.from({length:14},()=>[]);
 factors.forEach((edges,k)=>{for(const [x,y] of edges){if(color[x][y]!==undefined)throw Error('repeated edge');color[x][y]=color[y][x]=k;partner[x][k]=y;partner[y][k]=x;}});
 return {factors,color,partner};
}

module.exports={id,compose,inverse,match,isoms,factorTables};
