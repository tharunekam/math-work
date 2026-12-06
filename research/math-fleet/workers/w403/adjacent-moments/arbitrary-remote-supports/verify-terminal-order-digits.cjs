'use strict';
function runs(n){let r=0,last=0;while(n){const b=n%2;if(b&&!last)r++;last=b;n=Math.floor(n/2);}return r;}
function odd(n){while(n%2===0)n/=2;return n;}
function unit(n,h){const m=2**h,L=Math.max(h,3),J=2**L,U=[1];for(let i=1;i<J;i++)U[i]=U[i-1]*(i%2?i:1)%m;
 let out=1;while(n){out=out*U[n%J]%m;n=Math.floor(n/2);}return out;}
function audit(){
 const N=65536,raw=[];for(let h=2;h<=8;h++){
  const m=2**h,F=new Uint16Array(N+1);F[0]=1;for(let n=1;n<=N;n++)F[n]=F[n-1]*(odd(n)%m)%m;raw[h]=F;
 }
 let runChecks=0,windowChecks=0,stabilized=0,population=0;
 for(let n=0;n<=N;n++){const sign=(runs(n)+(n&1)+((n>>1)&1))%2?3:1;if(raw[2][n]!==sign)throw Error('run parity');runChecks++;
  if(n%13===0)for(let h=2;h<=8;h++){if(unit(n,h)!==raw[h][n])throw Error('window product');windowChecks++;}}
 for(let h=2;h<=8;h++)for(let A=Math.max(2,h-1);A<=16;A++){if(raw[h][2**A-1]!==raw[h][2**Math.max(2,h-1)-1])throw Error('stability');stabilized++;}
 const guarded=[];for(let h=2;h<=8;h++){
  const L=Math.max(h,3),m=2**h,g=unit(2**L,h),v=unit(5*2**L,h);let generated=new Set([1]),front=[1];
  while(front.length){const z=front.pop();for(const t of [g,v]){const k=z*t%m;if(!generated.has(k)){generated.add(k);front.push(k);}}}
  if(generated.size!==2**(h-1))throw Error('generators');
  for(const a of [1,5])for(const high of [0,1,6,27])for(const low of [0,1,5,31]){
   const u=high*2**(2*L+9)+low,w=a*2**(L+5);
   if(unit(u+w,h)!==(unit(u,h)*unit(w,h))%m)throw Error('guarded factor');}
  guarded.push({h,singleton:g,word101:v,generated:generated.size});
 }
 for(let Q=17;Q<=N;Q+=1){if(Q%2)continue;let s=0;for(let t=Q;t%2===0;t/=2)s++;
  const h=Math.min(4,s)+1;if(raw[h][Q-1]!==raw[h][15])population++;}
 return{runChecks,windowChecks,stabilized,guarded,illustrativeBound:N,excludedEvenTerminalOrdersFrom17:population};
}
module.exports={audit};if(require.main===module)console.log(JSON.stringify(audit(),null,2));
