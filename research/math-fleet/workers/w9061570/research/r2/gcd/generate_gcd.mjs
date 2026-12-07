function gcdPatterns(f,dmax){
 const [[A,k,u,D]]=[f===0?[740n,136n,199n,2391n]:[35730n,12460n,83338n,83339n]];
 const gcd=(a,b)=>{while(b){const z=a%b;a=b;b=z;}return a;};
 const B=10n**u, N=A*10n**k, first=(N+1n)/D, change=(B-1n)/D;
 let P=1n;const rows=[];for(let d=1;d<=dmax;d++){P*=B;const M=(P-1n)/D;
 let Q=first;const values=[];for(let r=0;r<d;r++){
 values.push(String(gcd(M,Q)));Q=(B*Q-change)%M;
 }rows.push({f,d,values});}return rows;
}
console.log(JSON.stringify([gcdPatterns(0,24),gcdPatterns(1,16)]));
