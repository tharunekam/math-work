'use strict';
// All arithmetic in this checker is exact for the finite test ranges below.
function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return Math.abs(a);}
function inverse(a,n){let x=0,y=1,u=n,v=a;while(v){const k=Math.floor(u/v);[u,v]=[v,u-k*v];[x,y]=[y,x-k*y];}if(u!==1)throw Error('nonunit');return (x%n+n)%n;}
function prime(q){if(q<2)return false;for(let d=2;d*d<=q;d++)if(q%d===0)return false;return true;}
function compact(q){
 const out=[];for(let a=Math.max(2,Math.ceil(q/2));a<=q;a++)for(let c=1;c<=q;c++)if(gcd(a,c)===1){
   const b=((-(q*q)*inverse(c,a))%a+a)%a,d=(q*q+b*c)/a;
   if(!Number.isInteger(d)||d>3*q||a*d-b*c!==q*q)throw Error('compact matrix');
   out.push([a,b,c,d]);
 }return out;
}
function traceAdj(A,B){return A[0]*B[3]-A[1]*B[2]-A[2]*B[1]+A[3]*B[0];}
function key(A,q,n){const t=inverse(q,n),v=A.map(x=>x*t%n);return v.join(',');}
function check(){
 let matrices=0,checked=0,meet=0,unipotent=0,escape=0;
 const samples=[];
 for(const n of [31,53,97,101,127,143,187,221,257,691,1009,5003,10403,20011]){
  const classes=new Map(),separated=new Set();let visited=0,fiberPairs=0,kept=0;
  const H=Math.floor(Math.min(n>500?104:35,(n-1)/6)),qs=Array.from({length:H+1},(_,i)=>i).filter(q=>q>H/2&&prime(q)&&n%q!==0);
  for(const q of qs)for(const A of compact(q)){
   matrices++;visited++;
   const z=key(A,q,n),prev=classes.get(z)||[];
   for(const [r,B] of prev){checked++;fiberPairs++;
    const delta=traceAdj(A,B)-2*q*r;
    if(delta%(n*n))throw Error('two rational lifts, trace divisibility');
    if(delta===0){meet++;
     const Z=[A[0]*B[3]-A[1]*B[2]-q*r,-A[0]*B[1]+A[1]*B[0],A[2]*B[3]-A[3]*B[2],-A[2]*B[1]+A[3]*B[0]-q*r].map(x=>x/n);
     if(Z.some(x=>!Number.isInteger(x))||Z[0]+Z[3]!==0||Z[0]*Z[3]!==Z[1]*Z[2])throw Error('nilpotence');
    }
   }prev.push([q,A]);classes.set(z,prev);
   const cut=17*H*H/n;let bad=false;
   for(let i=-Math.floor(Math.sqrt(cut));i<=Math.sqrt(cut)&&!bad;i++){
    for(let j=0;i*i+j*j<=cut;j++)if((j>0||i>0)&&gcd(i,j)===1&&(i*A[2]-j*A[0])%q===0){bad=true;break;}
   }
   if(!bad){if(separated.has(z))throw Error('separation');separated.add(z);kept++;}
  }
  samples.push({n,H,visited,fiberPairs,kept});
 }
 // Check the integer identity also on both branches of explicit rational congruence fixtures.
 const lifts=[[1,0,0,1],[1,2,0,1],[2,3,1,2],[3,2,1,1]];
 for(const n of [5,7,12,15,21])for(const q of [2,3,5,7,11])if(gcd(q,n)===1)for(const W of lifts){
  for(const B of [[q,n,0,q],[q,0,n,q],[q+n*n,n,n*q,q]]){
   // M = W(B/q), with B/q an upper or lower rational shear, or a product of two shears.
   const A=[W[0]*B[0]+W[1]*B[2],W[0]*B[1]+W[1]*B[3],W[2]*B[0]+W[3]*B[2],W[2]*B[1]+W[3]*B[3]];
   const delta=traceAdj(W,A)-2*q;if(delta%(n*n)||A[0]*A[3]-A[1]*A[2]!==q*q)throw Error('single target trace');
   if(!delta)unipotent++;else escape++;
  }
 }
 return {matrices,collisionPairs:checked,traceTwoPairs:meet,parabolicFixtures:unipotent,nonparabolicFixtures:escape,samples};
}
const result=check();
if(result.matrices!==116381||result.collisionPairs!==1491||result.traceTwoPairs!==1491||result.parabolicFixtures!==136||result.nonparabolicFixtures!==68||result.samples.find(row=>row.n===5003).kept!==12899)throw Error("unexpected replay");
console.log(JSON.stringify(result));
