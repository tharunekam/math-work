function compute() {
 const gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a};
 const prod=A=>A.reduce((a,b)=>a*b,1);
 const comb=(r,j)=>{if(j>r)return 0;let c=1;for(let i=1;i<=j;i++)c=c*(r-i+1)/i;return c};
 const insist=(b)=>{if(!b)throw Error("check failed")};
 let cases=0,crt_moment_checks=0,bonferroni_pointwise_checks=0;
 for(const P of [[3,5],[3,5,7],[5,7,11],[3,5,7,11]]) {
  const Q=prod(P),U=Array.from({length:Q},(_,i)=>i).filter(i=>gcd(i,Q)===1),N=P.length;
  for(const B of [2,4,10,50,686]) for(let s=1;s<10;s++){
   if(gcd(B*s,Q)!==1)continue;cases++;
   const hits=U.map(a=>P.filter(l=>(B*a+s)%l===0).length);
   for(let j=0;j<=N;j++){
    let expected=0;
    for(let mask=0;mask<(1<<N);mask++){
     const S=P.filter((_,i)=>mask&(1<<i));if(S.length!==j)continue;
     const denom=prod(S.map(l=>l-1));
     insist(U.filter(a=>S.every(l=>(B*a+s)%l===0)).length*denom===U.length);
     expected+=U.length/denom;crt_moment_checks++;
    }
    insist(hits.reduce((a,r)=>a+comb(r,j),0)===expected);crt_moment_checks++;
   }
   const left=hits.reduce((a,r)=>a+2**(N-r),0);
   const den=prod(P.map(l=>2*(l-1))),num=prod(P.map(l=>2*l-3));
   insist(left*den===U.length*2**N*num);crt_moment_checks++;
   for(let h=0;h<=N;h+=2)for(const r of hits){
    let sum=0;for(let j=0;j<=Math.min(r,h);j++)sum+=(-1)**j*comb(r,j)*2**(N-j);
    insist(2**(N-r)<=sum);bonferroni_pointwise_checks++;
   }
  }
 }
 const bgcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a};
 const mod=(a,m)=>((a%m)+m)%m;
 function inv(a,m){let r=m,s=mod(a,m),u=0n,v=1n;while(s){let q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v]}insist(r===1n);return mod(u,m)}
 const isprime=l=>{if(l<2)return false;for(let d=2;d*d<=l;d++)if(l%d===0)return false;return true};
 const primes=Array.from({length:381},(_,i)=>i+19).filter(isprime);
 const W=360360n,B=50n,k=10n,g=bgcd(W,B);let M=W/g,a=mod(-(k/g)*inv(B/g,M),M),i=0;const cert=[];
 for(let s=1;s<10;s++){let P=[];for(let j=0;j<4;j++){
  const l=BigInt(primes[i++]);insist(bgcd(l,B*BigInt(s)*M)===1n);
  const b=mod(-BigInt(s)*inv(B,l),l);a+=M*mod((b-a)*inv(M,l),l);M*=l;P.push(Number(l));
 }cert.push([s,P])}
 insist(bgcd(a,M)===1n&&(B*a+k)%W===0n);
 for(const [s,P] of cert){insist(P.every(l=>(B*a+BigInt(s))%BigInt(l)===0n));insist(2**P.length>12-s)}
 return {cases,crt_moment_checks,bonferroni_pointwise_checks,crt_successor_example:{q:5,B:50,k:10,a:String(a),modulus:String(M),offset_primes:cert}};
}

console.log(JSON.stringify(compute()));
