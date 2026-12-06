function paletteOptimum(blocks,R,k){
 const P=[];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)if(x*x+y*y<=R*R)P.push([x,y]);
 const N=P.length,all=P.map((_,i)=>i);
 const norms=P.map(([x,y])=>Uint32Array.from(P,([u,v])=>(x-u)**2+(y-v)**2));
 const adj=norms.map(row=>Uint8Array.from(row,d=>d&&blocks.every(b=>b.some(p=>d%p===0))?1:0));
 let nodes=0,balanced=0,primitive=0,pairChecks=0,hist={},primHist={},best=null,bestPrimitive=null;
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
 function search(A,C,start){
  nodes++;
  if(A.length===k){
   function trim(B,j){
    if(B.length===k){
     balanced++;let g=0,h={};for(const a of A)for(const b of B){let d=norms[a][b];h[d]=(h[d]||0)+1;g=gcd(g,d);pairChecks++}
     let m=Object.keys(h).length;hist[m]=(hist[m]||0)+1;
     const witness=()=>({A:A.map(a=>P[a]),B:B.map(b=>P[b]),palette:m,gcd:g,histogram:h});
     if(best===null||m<best.palette)best=witness();
     if(g===1){primitive++;primHist[m]=(primHist[m]||0)+1;if(bestPrimitive===null||m<bestPrimitive.palette)bestPrimitive=witness()}
     return;
    }
    for(let i=j;i<=C.length-(k-B.length);i++)trim([...B,C[i]],i+1)
   }
   trim([],0);return
  }
  for(let i=start;i<=N-(k-A.length);i++){let D=C.filter(j=>adj[i][j]);if(D.length>=k)search([...A,i],D,i+1)}
 }
 search([],all,0);
 return {blocks,R,k,N,nodes,balanced,primitive,pairChecks,paletteDistribution:hist,primitivePaletteDistribution:primHist,best,bestPrimitive};
}
const scopes=[[[[5,13,17],[29,37,41]],12,3],[[[5,13,17],[29,37,41]],16,4]];
console.log(JSON.stringify(scopes.map(s=>paletteOptimum(...s)),null,2));
