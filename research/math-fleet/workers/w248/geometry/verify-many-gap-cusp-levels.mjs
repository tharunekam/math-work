const B=[10n,3n,3n,1n],T=[1n,1n,0n,1n],I=[1n,0n,0n,1n];
const mat=(a,b)=>[a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]];
const inv=a=>[a[3],-a[1],-a[2],a[0]];
function checkTwoParameter(maxJ){
 const powers=[I];for(let i=1;i<=maxJ;i++)powers.push(mat(powers[i-1],B));
 let count=0,oldMax=0n;
 for(let j=5;j<=maxJ;j++){
  let prev=0n;
  for(let b=Math.ceil(j/5);b<=Math.floor(2*j/5);b++){
   const S=mat(mat(powers[j-b],T),powers[b]),[x,,n]=S;
   const Lj=powers[j][0]+powers[j][3],q=powers[j-2*b],Lq=q[0]+q[3];
   const A=powers[b][0],c=powers[b][2],k=1n+2n*c*(A-c);
   if(13n*n!==13n*powers[j][2]+Lj-Lq||n<=prev||n<=oldMax||k<2n||2n*k>=n||x*x%n!==k)throw Error('family arithmetic');
   const W=mat(mat(S,T),inv(S));
   if(W.some((v,i)=>(v%n+n)%n!==[1n,k,0n,1n][i])||W[0]*W[3]-W[1]*W[2]!==1n)throw Error('signed word');
   prev=n;count++;
  }
  if(prev>0n)oldMax=prev;
 }
 return {first:5,last:maxJ,distinctSignedLevels:count};
}
const result=checkTwoParameter(300);if(result.distinctSignedLevels!==9088)throw Error('unexpected level count');console.log(JSON.stringify(result));
