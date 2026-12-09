function replay(){
 const assert=(x)=>{if(!x)throw Error("replay assertion failed")};
 const sieve=Array(10000).fill(true);sieve[0]=sieve[1]=false;
 for(let k=2;k*k<10000;k++)if(sieve[k])for(let j=k*k;j<10000;j+=k)sieve[j]=false;
 const primes=sieve.flatMap((v,i)=>v?[BigInt(i)]:[]);
 const values=P=>{let Y=504n*P*P+1n;return [P,Y/13n,252n*P*P+1n,336n*P*P+1n,1008n*P*P+1n,12n*P-1n,12n*P+1n,1008n*P*P+11n,452n*Y*Y+52n]};
 const rows=[],counts=[];
 for(const side of [-1,1]){
  const ct=Array(6).fill(0);
  for(let a=1;4*(a+1)<=2301;a++)for(let b=0;2*(a+1)*(b+2)<=2301;b++)for(let c=0;(a+1)*(b+2)*(c+2)<=2301;c++){
   ct[0]++;if(a%2!==1||b%2!==(side===-1?1:0)||c%2!==(side===-1?0:1))continue;
   ct[1]++;let M=5n**BigInt(a)*7n**BigInt(b)*113n**BigInt(c), P=(M-BigInt(side))/12n;
   assert(12n*P+BigInt(side)===M&&P%2n===1n);if(P<=113n)continue;ct[2]++;
   let v=values(P),N=v[8];if(N%360360n!==0n||![13n,15n].includes(N%17n))continue;
   assert((504n*P*P+1n)%13n===0n);ct[3]++;
   let hit=null;
   for(let i=0;i<3&&!hit;i++)for(let q of primes)if(v[i]>q&&v[i]%q===0n){hit=[i,Number(q)];break}
   if(hit){rows.push([side,a,b,c,0,...hit]);continue}
   ct[4]++;
   for(let [j,d,t] of [[1,47,2],[1,499,2],[1,541,2],[1,6133,2],[3,69,4]])if((N-BigInt(j))%BigInt(d)===0n&&BigInt(d*d)<N-BigInt(j)&&2*t>j+2){
    let count=0;for(let k=1;k<=d;k++)if(d%k===0)count++;assert(count===t);hit=[j,d,t];break
   }
   assert(hit);rows.push([side,a,b,c,1,...hit]);ct[5]++;
  }counts.push(ct)
 }
 const bands=[0,0,0,0];let configs=0;
 for(let a=1;4*(a+1)<=1150;a++)for(let b=1;2*(a+1)*(b+1)<=1150;b++)for(let c=1;(a+1)*(b+1)*(c+1)<=1150;c++){
  let T=(a+1)*(b+1)*(c+1);bands[T<=460?0:T<=575?1:T<=767?2:3]++;
  configs+=4*(b===1?1:2)*(c===1?1:3)
 }
 const roots5=[];
 for(let [side,x] of [[5,3],[6,2]]){
  let opt=null,z0=null;for(let z=x;z<25;z+=5){let v=values(BigInt(z));if(v[3]%25n!==0n&&v[side]%25n!==0n&&opt===null)opt=z;if(v[side]%25n===0n){assert(v[3]%25n!==0n);z0=z}}
  assert(opt!==null&&z0!==null);roots5.push([side,x,opt,z0])
 }
 const roots=[];
 for(let [l,choices] of [[7,[[0,1],[5,3],[6,4]]],[113,[[0,1],[5,66],[6,47],[7,8]]]]){
  let L=BigInt(l);for(let [side,x] of choices){let X=BigInt(x),v=values(X);
   assert(X%L!==0n&&(504n*X*X+1n)%L!==0n&&[2,3,4].every(i=>v[i]%L!==0n));
   assert([5,6,7].every(i=>(v[i]%L===0n)===(i===side)));
   if(side)assert((side===7?2016n*X:12n)%L!==0n);roots.push([l,side,x])
  }
 }
 const fixed=[];
 for(let [l,x,e] of [[2,1,6],[3,1,2],[11,14,2],[13,3,2],[17,1,1],[17,4,1]]){
  let L=BigInt(l),X=BigInt(x),v=values(X),Y=504n*X*X+1n;
  assert(X%L!==0n&&v[2]%L!==0n);assert(l===13?Y%13n===0n&&Y%169n!==0n:Y%L!==0n);
  assert([5,6,7].every(i=>v[i]%L!==0n));assert([3,4].every(i=>(v[i]%L===0n)===(l===11&&i===3)));
  if(l===11)assert(v[3]%121n!==0n);if([2,3,11,13].includes(l))assert(v[8]%BigInt(l===2?8:l===3?9:l)===0n);if(l===17)assert([13n,15n].includes(v[8]%17n));
  fixed.push([l,x,e])
 }
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){let m=(5**a*7**b*113**c)%24;assert((m===11)===(a===1&&b===1&&c===0));assert((m===13)===(a===1&&b===0&&c===1))}
 for(let x=0;x<5;x++)assert((1008*x*x+11)%5!==0);
 for(let x=0;x<7;x++){assert((1008*x*x+11)%7===4);assert(x**3%7!==4)}
 for(let x=0;x<8;x++)assert(x*x%8!==3);
 return {counts,certificates:rows,bands,core_profiles:bands.reduce((a,b)=>a+b,0),side_and_branch_profiles:configs,roots5,roots,fixed}
}
console.log(JSON.stringify(replay()));
