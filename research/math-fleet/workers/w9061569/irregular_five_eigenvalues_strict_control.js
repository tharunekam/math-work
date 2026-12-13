"use strict";
function strictControl(){
 const q=5,pts=[];for(let i=0;i<q;i++)for(let j=0;j<q;j++)pts.push([1,i,j]);for(let i=0;i<q;i++)pts.push([0,1,i]);pts.push([0,0,1]);
 const n=pts.length,A=pts.map((v,i)=>pts.map((w,j)=>i!==j&&((v[0]*w[2]+v[2]*w[0]-2*v[1]*w[1])%q+q)%q===0?1:0));
 const v=2,x=3,w=17;
 const ok=(b,msg)=>{if(!b)throw Error(msg)};
 ok(A[v][x]===1&&A[x][w]===1&&A[v][w]===0,"marked deletion");
 A[x][w]=A[w][x]=0;
 const N=A.map(r=>r.reduce((s,b)=>s+b,0)),L=A.map((r,i)=>A.map((s,j)=>i!==j&&r.reduce((k,b,t)=>k+b*s[t],0)===0?1:0));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)ok(A[i].reduce((s,b,k)=>s+b*A[j][k],0)<=1,"C4");
 const E=[w],clean=pts.map((_,i)=>i).filter(i=>i!==w&&!A[i][w]);
 const leave=pts.map((_,i)=>i).filter(i=>L[v][i]);
 ok(JSON.stringify(leave)===JSON.stringify(E)&&clean.includes(v),"nonempty leave supported inside E");
 ok(Math.min(...N)===5&&N[v]===6&&leave.length+2*E.length+1<Math.min(...N),"strict capacity");
 let checks=0;for(const u of clean)if(u!==v&&!A[u][v]&&!L[u][v]){ok(A[u].reduce((s,b,k)=>s+b*L[k][v],0)===0,"clean ordinary pair");checks++}
 const tri=A[v].reduce((s,b,j)=>s+b*(1-L[v][j]),0);ok(tri===N[v],"triangle saturation");
 return {order:n,min_degree:Math.min(...N),high_degree:N[v],marked_vertex:v,removed_edge:[x,w],exception_set:E,leave_neighbors:leave,clean_vertices:clean.length,clean_ordinary_checks:checks,triangle_degree:tri,strict_inequality:[leave.length+2*E.length+1,Math.min(...N)]}
}
const a=strictControl(),b=strictControl();if(JSON.stringify(a)!==JSON.stringify(b))throw Error("nondeterminism");console.log(JSON.stringify(a,null,2));
