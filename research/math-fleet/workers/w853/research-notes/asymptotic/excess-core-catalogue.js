"use strict";
function catalogue(maxK,excess=3){
 const unit=1000000,table=Array.from({length:maxK+1},()=>new Map()),pos=table.map(()=>new Map()),weights=Array(maxK+1).fill(0),coreCounts=[];
 const fac=[1n];for(let j=1;j<=12;j++)fac[j]=fac[j-1]*BigInt(j);
 function gather(deg,matrix){
  const n=deg.length,edges=[],inc=Array(n).fill(0),ng=inc.map(()=>[]);let denom=1n,num=1n;
  for(let i=0;i<n;i++){let count=1;while(i+count<n&&deg[i+count]===deg[i])count++;denom*=fac[count];i+=count-1;}
  for(let i=0;i<n;i++){num*=fac[deg[i]-1];for(let j=i;j<n;j++){const v=matrix[i][j];if(!v)continue;denom*=fac[v];if(i===j)denom*=2n**BigInt(v);else{ng[i].push(j);ng[j].push(i);}for(let h=0;h<v;h++){edges.push([i,j]);inc[i]++;if(i!==j)inc[j]++;}}}
  const seen=new Set([0]);for(const i of seen)for(const j of ng[i])seen.add(j);if(seen.size<n)return;
  coreCounts[n]=(coreCounts[n]||0)+1;const w=Number((BigInt(unit)*num+denom-1n)/denom);if(!Number.isSafeInteger(w))throw Error("kernel weight");
  for(let mask=0;mask<2**n;mask++){const ls=edges.map(([i,j])=>((mask>>i)^(mask>>j))&1?1:2),min=ls.reduce((a,b)=>a+b,0);if(min>maxK)continue;
   function lengths(at,degree,list){if(at<edges.length){for(let l=ls[at];degree+l-ls[at]<=maxK;l+=2){list.push(l);lengths(at+1,degree+l-ls[at],list);list.pop();}return;}
    const multiples=new Map();for(let k=0;k<edges.length;k++){const [i,j]=edges[k];if(i!==j){const a=[i,j,list[k]].join(":");multiples.set(a,(multiples.get(a)||0)+1);}}
    const positive=[...multiples.values()].every(v=>v%2===0),dst=positive?pos:table;
    const key=edges.map(([i,j],k)=>[+(i===j),list[k],Math.max(inc[i],inc[j])].join(":")).sort().join(",");dst[degree].set(key,(dst[degree].get(key)||0)+w);weights[degree]+=w;if(!Number.isSafeInteger(weights[degree]))throw Error("kernel total");
   }lengths(0,min,[]);
  }
 }
 function make(deg){const n=deg.length,m=Array.from({length:n},()=>Array(n).fill(0)),left=deg.slice();
  function row(i){if(i===n){gather(deg,m);return;}
   const total=left[i];for(let loop=0;2*loop<=total;loop++){m[i][i]=loop;
    function fill(j,remain){if(j===n){if(!remain)row(i+1);return;}
     for(let v=0;v<=Math.min(left[j],remain);v++){m[i][j]=v;left[j]-=v;fill(j+1,remain-v);left[j]+=v;}
    }fill(i+1,total-2*loop);
   }
  }row(0);
 }
 for(let n=1;n<=2*excess;n++){function part(i,sum,limit,deg){if(i===n){if(!sum)make(deg);return;}for(let a=Math.min(limit,sum-(n-i-1)*3);a>=3;a--)part(i+1,sum-a,a,deg.concat(a));}part(0,2*(n+excess),2*(n+excess),[]);}
 const conv=m=>[...m].map(([k,weight])=>({edges:k.split(",").map(s=>s.split(":").map(Number)),weight}));
 return {unit,coreCounts,weights,signatures:table.map(conv),positive:pos.map(conv)};
}
module.exports={catalogue};