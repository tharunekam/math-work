const C5=Array.from({length:5},(_,i)=>(1<<((i+1)%5))|(1<<((i+4)%5)));
const bitCount=n=>n.toString(2).replace(/0/g,"").length;
let best={};
for(let x=0;x<32;x++)for(let y=0;y<32;y++){
 if((x===0)!=(y===0))continue;
 const M=C5.map((_,i)=>x>>i&1?y:0);let err=[];
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)if((M[i]>>j&1)!==(C5[i]>>j&1)||(M[j]>>i&1)!==(C5[j]>>i&1))err.push((1<<i)|(1<<j));
 let tau=5;for(let s=0;s<32;s++)if(err.every(e=>(e&s)!==0))tau=Math.min(tau,bitCount(s));
 let nu=0;for(let i=0;i<err.length;i++){nu=Math.max(1,nu);for(let j=i+1;j<err.length;j++)if(!(err[i]&err[j]))nu=2;}
 const r=x===0?0:1,z=best[r]??={matrices:0,minEdges:10,minVertexCover:5,minMatching:3,dist:{}};
 z.matrices++;z.minEdges=Math.min(z.minEdges,err.length);z.minVertexCover=Math.min(z.minVertexCover,tau);z.minMatching=Math.min(z.minMatching,nu);const grp=[err.length,tau,nu].join(',');z.dist[grp]=(z.dist[grp]||0)+1;
}
if (best[0].matrices!==1 || best[0].minEdges!==5 || best[0].minVertexCover!==3 || best[0].minMatching!==2) throw Error("Rank-zero error graph mismatch.");
if (best[1].matrices!==961 || best[1].minEdges!==4 || best[1].minVertexCover!==2 || best[1].minMatching!==2) throw Error("Rank-one error graph mismatch.");
console.log(JSON.stringify(best));