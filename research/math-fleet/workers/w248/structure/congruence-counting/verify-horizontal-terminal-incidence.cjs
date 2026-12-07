'use strict';
const {direct}=require('./literal-horizontal-terminal-incidence.cjs');
const {frame,check}=require('./euclidean-translation-certificates.cjs');
const oddFrames=[[9,2],[7,-5],[7,-2],[7,-4],[11,-4],[11,-5],[7,-6],[9,-5]];
function verify(){
 const rows=require('./horizontal-terminal-incidence-small.json'),extra=[55,61,69,70,73,79,81,82,85,87,89,97,101,109,117,127];
 const levels=[...Array.from({length:50},(_,i)=>4+i),...extra];
 if(rows.length!==levels.length)throw Error('level coverage');
 for(const [i,n] of levels.entries()){const z=direct(n);if(JSON.stringify(z)!==JSON.stringify(rows[i])||z.P<2*z.q||z.P+2*z.E-2*z.Eprev<2*Math.ceil(3*z.t/2))throw Error('physical comparison '+n);}
 let nOdd=0;const used=oddFrames.map(()=>0);
 for(let n=53;n<=1339;n+=2){let ok=false;
  for(const [i,[z,x]] of oddFrames.entries()){
   const f=frame(n,z,x);if(!f)continue;
   const e=(f.b%n+n)%n,b=Math.min(e,n-e),k=Math.ceil((b+f.cost)/2);
   if(b<f.cost||2*k>=n)continue;
   const sign=e===b?1:-1;let tail=((sign*k-e)%n+n)%n;if(2*tail>n)tail-=n;
   const cost=f.cost+Math.abs(tail);if(cost>k)throw Error('word length');
   check(n,sign*k,z,x,tail,cost);ok=true;used[i]++;break;
  }if(!ok)throw Error('odd split cutoff '+n);nOdd++;
 }
 return {physical:rows.length,minimum:levels[0],maximum:Math.max(...levels),oddNonwrap:nOdd,oddFrameUses:used,
  signedOrderChecked:rows.reduce((n,r)=>{const z=r.n;let f=z*z*z,t=z;for(let p=2;p*p<=t;p++)if(t%p===0){f=f/(p*p)*(p*p-1);while(t%p===0)t/=p;}if(t>1)f=f/(t*t)*(t*t-1);return n+Math.round(f);},0)};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify};
