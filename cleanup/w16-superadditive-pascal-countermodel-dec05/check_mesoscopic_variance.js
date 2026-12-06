// Exhaustive finite replay of BoundaryMesoscopicMixing.md.
function replay(){
 let graphs=0,subsets=0,checks=0;const sum=x=>x.reduce((a,b)=>a+b,0);
 function ck(b){checks++;if(!b)throw Error("variance budget failure "+graphs+" "+subsets)}
 for(let n=2;n<=6;n++){let es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j]);for(let mask=0;mask<2**es.length;mask++){const H=Array.from({length:n},()=>Array(n).fill(0));es.forEach(([i,j],k)=>H[i][j]=H[j][i]=(mask>>k)&1);const V=Array.from({length:n},(_,i)=>i);let A=V.filter(i=>2*sum(H[i])<=n-1),B=V.filter(i=>!A.includes(i));if(A.length<B.length){[A,B]=[B,A];for(let i of V)for(let j of V)if(i!==j)H[i][j]=1-H[i][j]}const M=A.length,L=B.length;let p=Math.max(2,L,...A.flatMap(i=>A.filter(j=>i!==j).map(j=>sum(V.map(w=>H[i][w]*H[j][w])))));let t=p-L;let d=A.map(i=>sum(A.map(w=>H[i][w]))),m=A.map(i=>sum(B.map(w=>1-H[i][w])));graphs++;for(let bits=1;bits<2**M;bits++){let ids=A.map((_,i)=>i).filter(i=>(bits>>i)&1),s=ids.length;let a=A.map(w=>sum(ids.map(i=>H[A[i]][w]))),D=sum(ids.map(i=>d[i])),U=sum(ids.map(i=>m[i])),Q=sum(a.map(v=>v*v)),bound=D+t*s*(s-1)+2*(s-1)*U;subsets++;ck(sum(a)===D);ck(Q<=bound);let varScaled=sum(a.map(v=>(M*v-D)**2));ck(varScaled===M*M*Q-M*D*D);ck(varScaled<=M*M*bound-M*D*D);}}}return{graphs,subsets,checks,failures:0};
}
console.log(JSON.stringify(replay()));
