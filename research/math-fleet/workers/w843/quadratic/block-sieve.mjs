function trial(x, primes, tighter, capped) {
 const X=BigInt(x);let M=1;while(2n**BigInt(M)<X)M*=2;
 if(tighter) M=2**BigInt(X.toString(2).length).toString(2).length;
 const baseOrder=tighter?10:14, exponent=tighter?26n:34n;
 const B=2n**BigInt(M), groups=[];for(let a=M/2,j=0;a>=1;a/=2,j++){
   const lo=2n**BigInt(a),hi=2n**BigInt(2*a);groups.push({j,a,lo,hi,r:baseOrder+2*j,ps:primes.filter(p=>p<=x&&BigInt(p)>lo&&BigInt(p)<=hi)});
 }
 if(groups.flatMap(g=>g.ps).sort((a,b)=>a-b).join()!==primes.filter(p=>p>2&&p<=x).join())throw Error("incomplete dyadic partition");
 const choose=(n,k)=>{if(k>n)return 0n;let v=1n;for(let t=1;t<=k;t++)v=v*BigInt(n-t+1)/BigInt(t);return v};
 let period=x>=2?2n:1n,positive=1n,loss=0n,mainCount=1n,extraCount=0n,info=[],largest=1n,extraLargest=0n;
 for(const g of groups){
  let D=1n,phi=1n,V=Array(g.r+2).fill(0n);V[0]=1n;
  for(const q of g.ps){let p=BigInt(q);D*=p;phi*=p-1n;for(let j=g.r+1;j>=0;j--)V[j]=p*V[j]+(j?V[j-1]:0n)}
  let U=0n,N=0n;for(let j=0;j<=g.r;j++){U+=j%2?-V[j]:V[j];N+=choose(g.ps.length,j)}
  const E=V[g.r+1],C=choose(g.ps.length,g.r+1);
  if(U<phi||81n*phi<D||E*2n**BigInt(g.r+1)>16n*D)throw Error("block density or factorial bound failed");
  if(tighter && E*3n**BigInt(g.r+1)>729n*D)throw Error("three-weight estimate failed");
  const product=(n)=>g.ps.slice(-n).reduce((u,p)=>u*BigInt(p),1n),curLargest=product(g.r);
  extraLargest=extraLargest*curLargest>largest*product(g.r+1)?extraLargest*curLargest:largest*product(g.r+1);
  largest*=curLargest;
  loss=loss*U+positive*E;positive*=U;period*=D;
  extraCount=extraCount*N+mainCount*C;mainCount*=N;
  info.push({level:g.j,size:g.ps.length,upper_order:g.r,positive_factor:true});
 }
 const numerator=positive-loss,terms=(x>=2?2n:1n)*(mainCount+extraCount),bound=capped?2n*X**11n*B**15n:2n*B**exponent;
 const maximum=(x>=2?2n:1n)*(extraLargest>largest?extraLargest:largest);
 if(B>(2n*X)**2n||maximum>bound||terms>bound||2n*X*numerator<period)throw Error("uniform polynomial bound failed");
 if(tighter && 8n*loss>3n*positive)throw Error("relative errors exceed three eighths");
 const H=2n*X*bound+1n,universal=capped?2n**32n*X**42n:2n**(2n*exponent+2n)*X**(2n*exponent+1n);
 if(H*numerator<=terms*period||H>universal+1n)throw Error("insufficient integer rounding budget");
 return {x,M,B:B.toString(),groups:info,Y_upper:universal.toString(),actual_term_count:terms.toString(),max_product:maximum.toString()};
}
function main(tighter,capped){
 const max=10000,composite=new Uint8Array(max+1),primes=[];for(let n=2;n<=max;n++)if(!composite[n]){primes.push(n);for(let k=n*n;k<=max;k+=n)composite[k]=1}
 const samples=[1,2,3,5,11,31,61,97,137,251,541,997,2003,5003,10000];
 const hits=[0,1,3,8,14,15,16,17,18,19,20,24,31,60],choose=(n,k)=>{if(k>n)return 0n;let v=1n;for(let j=1;j<=k;j++)v=v*BigInt(n-j+1)/BigInt(j);return v};
 let pointwise=0;const vals=Array.from({length:3},(_,j)=>hits.map(n=>{const r=(tighter?10:14)+2*j,U=n?choose(n-1,r):1n,E=choose(n,r+1),Q=BigInt(n===0);if(U<Q||U-E>Q)throw Error("single-block envelope");return {U,E,Q}}));
 for(const a of vals[0])for(const b of vals[1])for(const c of vals[2]){const lo=a.U*b.U*c.U-a.E*b.U*c.U-a.U*b.E*c.U-a.U*b.U*c.E;if(lo>a.Q*b.Q*c.Q)throw Error("pointwise product inequality");pointwise++}
 const grid=[...new Set([...Array.from({length:1000},(_,i)=>i+1),...samples])].sort((a,b)=>a-b);
 const rows=[];for(const x of grid){const result=trial(x,primes,tighter,capped);if(samples.includes(x))rows.push(result)}
 return {pointwise_triples:pointwise,checked_cutoffs:grid.length,rows};
}
console.log(JSON.stringify(main(process.argv.includes("--53")||process.argv.includes("--42"),process.argv.includes("--42")),null,2));
