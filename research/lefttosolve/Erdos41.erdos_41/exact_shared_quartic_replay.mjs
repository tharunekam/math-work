function checkShared(values){const n=values.length,u=values.map(BigInt),N=BigInt(n),L=u.reduce((a,b)=>a+b,0n),Q=u.reduce((a,b)=>a+b*b,0n);let e=0n,tags=0n;for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++)for(let d=0;d<n;d++){let h=(a===c)+(a===d)+(b===c)+(b===d);let w=(u[a]+u[b])*(u[c]+u[d]);if(h)e+=w;tags+=BigInt(h)*w;}let exp=4n*((N*N-3n*N+3n)*Q+3n*(N-1n)*L*L),cover=4n*(N*N*Q+3n*N*L*L);if(e!==exp||tags!==cover)throw Error('mismatch');return [String(e),String(cover)];}
for(let n=0;n<=15;n++){
  checkShared(Array.from({length:n},(_,i)=>i*i));
  checkShared(Array.from({length:n},(_,i)=>((i*i+7*i)%13)-3));
  checkShared(Array(n).fill(1));
}
console.log('48 weighted totals agree for all ordered quadruples and four shared-coordinate tags');
