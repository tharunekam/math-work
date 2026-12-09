'use strict';
/* Linear rank-gap consequences of the ordered direction angles of opposite diameters. */
function matchingDirectionOrder(n,diameters,rankCount=8){
 const half=n/2,id=Array.from({length:n},()=>[]);let e=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)id[i][j]=id[j][i]=e++;
 const D=new Set(diameters);
 if(n%2||!Array.from({length:half},(_,j)=>D.has(id[j][j+half])).every(Boolean))return ()=>({ok:true,changed:false});
 const opp=v=>(v+half)%n,forms=[],seen=new Set();
 function add(row,i,j,sign){const k=opp(i),l=opp(j);for(const [a,b,c] of [[k,j,1],[i,l,1],[i,j,-1],[k,l,-1]]){const h=id[a][b];row.set(h,(row.get(h)||0)+c*sign);}}
 for(let i=0;i<n;i++)for(let u=1;u<half;u++)for(let v=u+1;v<half;v++){
  const row=new Map();add(row,i,(i+u)%n,1);add(row,i,(i+v)%n,-1);
  const a=[...row].filter(x=>x[1]).sort((a,b)=>a[0]-b[0]),k=a.join('|');
  if(!seen.has(k)){forms.push(a);seen.add(k);}
 }
 function step(d){let changed=false;
  for(const row of forms){const gap=Array(rankCount).fill(0),rank=[];for(const [e,c] of row){const t=c>0?d[e]:(d[e]&-d[e]),z=32-Math.clz32(t);rank.push(z);for(let h=0;h<z;h++)gap[h]+=c;}
   if(Math.max(...gap)<=0)return {ok:false,rule:'diameter-direction-order'};
   for(let j=0;j<row.length;j++){const [e,c]=row[j],z=rank[j];if(!(d[e]&(d[e]-1)))continue;
    let mask=0;for(let a=d[e];a;a&=a-1){const b=a&-a,r=32-Math.clz32(b);let have=false;
     for(let h=0;h<rankCount;h++)if(gap[h]+c*((h<r?1:0)-(h<z?1:0))>0){have=true;break;}
     if(have)mask|=b;
    }if(!mask)return {ok:false,rule:'diameter-direction-domain'};
    if(mask!==d[e]){d[e]=mask;changed=true;}
   }
  }return {ok:true,changed};
 }return step;
}
module.exports={matchingDirectionOrder};
