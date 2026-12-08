const max=8,bits=new Uint8Array(1<<max);for(let k=1;k<bits.length;k++)bits[k]=bits[k>>1]+(k&1);
const deg=Array(max).fill(0),counts=Array(max+1).fill(0),maxEdges=Array(max+1).fill(0);
function extend(n,e){
 counts[n]++;maxEdges[n]=Math.max(maxEdges[n],e);if(n===max)return;
 function choose(start,mask){
  for(let i=0;i<n;i++)if(bits[deg[i]&mask]>2)return;
  for(let i=0;i<n;i++)if(mask&(1<<i))deg[i]|=1<<n;
  deg[n]=mask;extend(n+1,e+bits[mask]);deg[n]=0;
  for(let i=0;i<n;i++)if(mask&(1<<i))deg[i]^=1<<n;
  for(let i=start;i<n;i++)if(!(deg[i]&mask)){
   let ok=true;for(let j=0;j<i;j++)if(mask&(1<<j)&&bits[deg[i]&deg[j]]>=2){ok=false;break;}
   if(ok)choose(i+1,mask|(1<<i));
  }
 }
 choose(0,0);
}
extend(0,0);
console.log(JSON.stringify({graphs:counts,maxEdges}));
