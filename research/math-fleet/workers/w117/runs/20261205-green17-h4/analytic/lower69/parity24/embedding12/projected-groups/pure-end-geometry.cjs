'use strict';
function endGeometry(n,k,first,last,firstOnly=false) {
  const bounds=[[17,1],[34,2],[51,3],[62,4],[73,5],[85,6],[102,8]].filter(([w])=>w<=n);
  const inf=100000, ranks=k+2, reach=Array.from({length:ranks},()=>Array(ranks).fill(inf));
  for(let a=0;a<ranks;a++){reach[a][a]=0;if(a)reach[a][a-1]=-1}
  for(const [w,t]of bounds)for(let a=0;a+t<ranks;a++)reach[a][a+t]=Math.min(reach[a][a+t],w);
  for(let m=0;m<ranks;m++)for(let a=0;a<ranks;a++)for(let b=0;b<ranks;b++)reach[a][b]=Math.min(reach[a][b],reach[a][m]+reach[m][b]);
  const points=[-1,first],known=[[0,-1],[1,first],[k,last],[k+1,n]];
  if(known.some(([a,x])=>known.some(([b,y])=>y-x>reach[a][b])))return{n,k,first,last,nodes:0,sets:[]};
  const lows=[],highs=[];for(let h=0;h<ranks;h++){lows[h]=Math.max(...known.map(([a,x])=>x-reach[h][a]));highs[h]=Math.min(...known.map(([a,x])=>x+reach[a][h]))}
  const members=Array.from({length:n},()=>[]),byEnd=Array.from({length:n},()=>[]),rows=[],pending=new Int16Array(n),ban=new Int16Array(n);
  if((first+last)%2===0)ban[(first+last)/2]=1;
  for(let d=1;16*d<n;d++)for(let a=0;a+16*d<n;a++){
    const row=Array.from({length:17},(_,j)=>a+j*d);if(row.includes(first)||row.includes(last))continue;
    const rr=row.filter(x=>first<x&&x<last&&!ban[x]);if(rr.length===0)return{n,k,first,last,nodes:0,sets:[]};const id=rows.length;
    rows.push(rr);byEnd[rr.at(-1)].push(id);pending[rr.at(-1)]++;for(const j of rr)members[j].push(id);
  }
  const hits=new Int8Array(rows.length),sets=[];let left=rows.length,nodes=0;
  function go(h,prev,e){nodes++;if(h===k){if(!left)sets.push([...points.slice(1),last]);return}
    while(e<n&&!pending[e])e++;
    let lo=Math.max(prev+1,lows[h]),hi=Math.min(e,highs[h]);for(let t=1;t<h;t++)hi=Math.min(hi,points[t]+reach[t][h]);
    if(e<n)for(const rr of byEnd[e])if(!hits[rr]){const row=rows[rr];let q=row.length-1;while(q>=0&&row[q]>prev&&ban[row[q]])q--;if(q<0||row[q]<=prev)return;hi=Math.min(hi,row[q])}
    for(let j=lo;j<=hi;j++){if(ban[j])continue;
      for(const id of members[j])if(!hits[id]++){left--;pending[rows[id].at(-1)]--}
      for(let t=1;t<h;t++){const b=2*j-points[t];if(b<last)ban[b]++}
      const mid=(j+last)/2;if(Number.isInteger(mid))ban[mid]++;
      points.push(j);go(h+1,j,e);points.pop();if(firstOnly&&sets.length)return;
      if(Number.isInteger(mid))ban[mid]--;for(let t=1;t<h;t++){const b=2*j-points[t];if(b<last)ban[b]--}
      for(const id of members[j])if(!--hits[id]){left++;pending[rows[id].at(-1)]++}
    }
  }
  go(2,first,first+1);return{n,k,first,last,nodes,sets}
}
if(require.main===module){const [n,k,first,last]=process.argv.slice(2).map(Number);console.log(JSON.stringify(endGeometry(n,k,first,last)))}
module.exports={endGeometry};
