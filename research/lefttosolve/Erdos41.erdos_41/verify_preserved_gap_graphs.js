'use strict';
function realizes(n,edges,expectB3){
 const A=Array.from({length:n},(_,i)=>32n**BigInt(2*(i+1))),B=[];
 let next=2*n+1;
 for(const [i,j] of edges){const b=32n**BigInt(next);next+=2;B.push(b,b+A[j]-A[i]);}
 const D=new Set();for(let j=0;j<B.length;++j)for(let i=0;i<j;++i)D.add(B[j]-B[i]);
 const G=new Set(edges.map(e=>e.join(',')));
 for(let j=0;j<n;++j)for(let i=0;i<j;++i)if(D.has(A[j]-A[i])!==G.has([i,j].join(',')))throw Error('wrong graph');
 const T=new Set();let unique=true;
 outer:for(let k=0;k<B.length;++k)for(let j=0;j<=k;++j)for(let i=0;i<=j;++i){
   const s=B[i]+B[j]+B[k];if(T.has(s)){unique=false;break outer;}T.add(s);
 }
 if(unique!==expectB3)throw Error('triangle status mismatch');
 return {vertices:n,edges:edges.length,rowSites:B.length,checkedTriples:T.size,B3:unique};
}
const out=[];
for(const n of [6,9,12]){
 let edges=[];for(let j=1;j<n;++j)for(let i=0;i<j;++i)if(i%2!==j%2)edges.push([i,j]);
 out.push(realizes(n,edges,true));
}
out.push(realizes(5,[[0,1],[1,2],[2,3],[3,4],[0,4]],true));
out.push(realizes(3,[[0,1],[1,2],[0,2]],false));
console.log(JSON.stringify(out));

// Receipt: [{"vertices":6,"edges":9,"rowSites":18,"checkedTriples":1140,"B3":true},{"vertices":9,"edges":20,"rowSites":40,"checkedTriples":11480,"B3":true},{"vertices":12,"edges":36,"rowSites":72,"checkedTriples":64824,"B3":true},{"vertices":5,"edges":5,"rowSites":10,"checkedTriples":220,"B3":true},{"vertices":3,"edges":3,"rowSites":6,"checkedTriples":38,"B3":false}]
