'use strict';
function sparsePermanent(n,inner){
 const diff=[];for(let j=1;j<inner.length;j++)if(inner[j]!==j)diff.push([j,inner[j]-j]);
 const radius=diff.reduce((a,[j])=>Math.max(a,j),0),masks=2**(radius+1),stride=n+2,square=stride**2,block=stride**3;
 const pop=Array(masks).fill(0);for(let i=1;i<masks;i++)pop[i]=pop[i>>1]+(i&1);
 let layer=new Map([[0,1n]]);const states=[1];const factors=new Map();
 const scaled=(x,k)=>{if(k===1)return x;if(k===-1)return -x;let m=factors.get(k);if(m===undefined){m=BigInt(k);factors.set(k,m)}return x*m};
 for(let i=0;i<n;i++){let next=new Map(),left=n-i-1;
   for(const [id,val] of layer){if(!val)continue;const flags=Math.floor(id/block),rowMask=Math.floor(flags/masks),colMask=flags%masks;
     const low=id%block,k=Math.floor(low/square),r=Math.floor(low/stride)%stride,c=low%stride;
     function col(R,C,K,X,Y,rf){
       function put(rr,cc,a,b,f,cf){
         const mult=rf*cf;if(!mult)return;const nr=rr>>>1,nc=cc>>>1,l=a+pop[nc]-pop[nr];
         if(a<b||l<f||a+pop[nc]>left||l+pop[nr]>left)return;
         const idx=(nr*masks+nc)*block+(a*stride+b)*stride+f;
         next.set(idx,(next.get(idx)||0n)+scaled(val,mult));
       }
       if(C&1){put(R,C^1,K,X,Y,1);return}
       put(R,C,K,X,Y,-i);put(R,C,K,X,Y+1,1);
       if(K>X)put(R,C,K-1,X,Y,K-X);if(X)put(R,C,K-1,X-1,Y,X*i);
       for(const[d,dv]of diff)if(i+d<n&&!(R&(1<<d)))put(R|(1<<d),C,K,X,Y,dv);
     }
     if(rowMask&1){col(rowMask^1,colMask,k,r,c,1);continue}
     col(rowMask,colMask,k+1,r,c,-i);col(rowMask,colMask,k+1,r+1,c,1);
     const l=k+pop[colMask]-pop[rowMask];
     if(l>c)col(rowMask,colMask,k,r,c,l-c);if(c)col(rowMask,colMask,k,r,c-1,c*i);
     for(const[d,dv]of diff)if(i+d<n&&!(colMask&(1<<d)))col(rowMask,colMask|(1<<d),k,r,c,dv);
   }
   layer=next;states.push(layer.size);
 }return {n,inner,permanent:String(layer.get(0)||0n),states};
}

function direct(profile) {
  const n=profile.length,dp=Array(1<<n).fill(0n);dp[0]=1n;
  for(let mask=0;mask<dp.length-1;mask++){
    let row=0;
    for(let v=mask;v;v&=v-1)row++;
    for(let j=0;j<n;j++)if(!(mask&(1<<j)))
      dp[mask|(1<<j)]+=dp[mask]*BigInt(profile[Math.abs(row-j)]);
  }
  return dp.at(-1);
}
function run(){
  const special=[0,4,1,2,3],checks=[];
  for(let n=5;n<=10;n++){
    const profile=Array.from({length:n},(_,d)=>special[d]??d);
    const v=sparsePermanent(n,special).permanent;
    if(v!==String(direct(profile)))throw Error('independent subset permanent');
    checks.push({n,permanent:v});
  }
  const claim=sparsePermanent(45,special),natural=sparsePermanent(45,[0]);
  const margin=BigInt(claim.permanent)-BigInt(natural.permanent),E=12n;
  if(margin<=0n || margin*(256n*45n**2n-E)<=E*BigInt(natural.permanent))throw Error('required strict margin');
  return {checks,order:45,energy:12,profile:special,permanent:claim.permanent,natural:natural.permanent,difference:String(margin),maximumStates:Math.max(...claim.states),states:claim.states};
}
module.exports={sparsePermanent,direct,run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
