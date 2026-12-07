'use strict';
function grouped(horizon,free=0){
 const weights=Array.from({length:horizon+1},()=>[]);
 for(let k=2;k<=9;k++)if(k!==free)for(let n=k;n<=horizon;n*=2)weights[n].push(k);
 const part=Array(horizon+1).fill(0);part[0]=1;
 for(let k=1;k<=9;k++)for(let n=k;n<=horizon;n++)part[n]+=part[n-k];
 if(Math.max(...part)>2**30)throw Error('polynomial overflow');
 const H=new Int32Array(horizon+1),C=new Int8Array(horizon+1),A=new Int8Array(horizon+1),R=new Int32Array(horizon+1);
 H[0]=C[0]=A[0]=R[0]=1;
 const counts=[1,...Array(horizon).fill(0)];let maximum=0,states=0;
 function binom(n,j){let v=1;for(let k=1;k<=j;k++)v=v*(n+1-k)/k;return v}
 function act(n,s,insert){
   if(insert){for(let i=horizon;i>=n;i--)H[i]+=s*H[i-n]}
   else{for(let i=n;i<=horizon;i++)H[i]-=s*H[i-n]}
 }
 function visit(n,mult){
   if(n>horizon)return;states++;
   let old=0;for(let j=1;j<n;j++)old+=A[j]*R[n-j];
   const v=weights[n].length;
   for(let neg=0;neg<=v;neg++){
     const u=mult*binom(v,neg);
     for(let j=0;j<v;j++)act(n,j<neg?-1:1,true);
     let r=H[n];if(free)for(let j=1;j*free<n;j++)r+=C[j]*H[n-j*free];
     const choice=free&&n%free===0;
     for(const c of choice?[-1,1]:[0]){
       if(choice)C[n/free]=c;
       R[n]=r+c;
       // The target is forced to zero by even parity, and is +1 or -1 otherwise.
       const parity=part[n]%2;
       for(const target of parity?[-1,1]:[0]){
         const s=target-old-R[n];if(s!==-1&&s!==1)continue;
         A[n]=s;counts[n]+=u;if(!Number.isSafeInteger(counts[n]))throw Error('unsafe multiplicity');
         maximum=Math.max(maximum,n);visit(n+1,u);
       }
     }
     for(let j=v-1;j>=0;j--)act(n,j<neg?-1:1,false);
   }
 }
 visit(1,1);return {horizon,unrestricted:free?[1,free]:[1],maximum,states,counts:counts.slice(0,maximum+2)};
}
module.exports={grouped};
if(require.main===module)console.log(JSON.stringify(grouped(Number(process.argv[2]||100),Number(process.argv[3]||0)),null,2));
