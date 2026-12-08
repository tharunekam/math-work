"use strict";
function primesUpTo(m){const t=new Uint8Array(m+1),P=[];for(let i=2;i<=m;i++)if(!t[i]){P.push(i);if(i*i<=m)for(let j=i*i;j<=m;j+=i)t[j]=1;}return P;}
function gcdP(a,b){while(b){const q=a%b;a=b;b=q;}return a<0n?-a:a;}
function powP(a,k,n){let r=1n;while(k){if(k&1n)r=r*a%n;a=a*a%n;k>>=1n;}return r;}
function probableP(n){if(n===2n)return true;if(n<2n||n%2n===0n)return false;let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++}
 for(const b of [2,3,5,7,11,13,17,19]){if(BigInt(b)>=n)continue;let v=powP(BigInt(b),d,n);if(v===1n||v===n-1n)continue;let yes=false;
 for(let i=1;i<s;i++){v=v*v%n;if(v===n-1n){yes=true;break;}}if(!yes)return false;}return true;}
function rhoP(n,seed,budget){if(n%2n===0n)return 2n;
 let y=BigInt(seed+2),c=BigInt(2*seed+1),r=1,used=0;const f=x=>(x*x+c)%n;
 while(used<budget){const x=y;for(let i=0;i<r;i++)y=f(y);used+=r;for(let k=0;k<r;k+=96){
 let s=y,q=1n;for(let i=0;i<Math.min(96,r-k);i++){y=f(y);q=q*(x-y)%n;}let g=gcdP(q,n);
 if(g===n){for(let i=0;i<Math.min(96,r-k);i++){s=f(s);g=gcdP(x-s,n);if(g>1n)break;}}
 if(g>1n&&g<n)return g;if(g===n)return null;}used+=r;r*=2;
 }return null;
}
function squareFloor(n){if(n<0n)throw Error("negative square root");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
function rejectsTwoFactors(n,F){
 if(F*F>n)return true;
 if(F**3n<=n)return false;
 const R=(n-1n)/F;
 let sum=R%F;if(sum===0n)sum=F;
 if(R<sum)return true;
 const product=(R-sum)/F,disc=sum*sum-4n*product;
 return disc<0n||squareFloor(disc)**2n!==disc;
}
function construct(subjects,limit=150000){
 const pp=primesUpTo(60000),rows={},unresolved=[];
 function cert(n){
  if(n<200000n){if(n<2n)return false;for(let q=2n;q*q<=n;q++)if(n%q===0n)return false;return true;}
  if(rows[String(n)])return true;
  if(!probableP(n))return false;
  const factors=new Map();let rest=n-1n,product=1n;
  function consume(p){let e=0;while(rest%p===0n){rest/=p;product*=p;e++}if(e)factors.set(String(p),e);}
  for(const p0 of pp){const p=BigInt(p0);if(p*p>rest)break;if(rest%p===0n)consume(p);}
  const queue=rest>1n?[rest]:[];
  while(!rejectsTwoFactors(n,product)&&queue.length){const v=queue.shift();if(rest%v!==0n)continue;
   if(probableP(v)){if(cert(v))consume(v);continue;}
   let g=null;for(let j=0;j<4&&!g;j++)g=rhoP(v,j,limit);if(g){queue.push(g,v/g);}}
  if(!rejectsTwoFactors(n,product))return false;
  const witnesses=[];for(const [p,e] of factors){const q=BigInt(p);let a=2n;
   for(;a<150n;a++)if(powP(a,n-1n,n)===1n&&gcdP(powP(a,(n-1n)/q,n)-1n,n)===1n)break;
   if(a>=150n)return false;witnesses.push([p,e,String(a)]);}
  rows[String(n)]=witnesses;return true;
 }
 const done=[];for(const p of subjects){if(cert(BigInt(p)))done.push(p);else unresolved.push(p);}
 return {algorithm:"Pocklington order witnesses with independent two-factor discriminant when F exceeds the cube root; trial leaves below 200000",done,unresolved,rows};
}
function verifyPocklington(data){
 const seen=new Set();
 function check(v){const n=BigInt(v);if(seen.has(v))return;
  if(n<200000n){if(n<2n)throw Error("leaf");for(let i=2n;i*i<=n;++i)if(n%i===0n)throw Error("composite leaf");}
  else{const row=data.rows[v],qs=new Set();let F=1n;if(!row)throw Error("missing "+v);
   for(const [q0,e,a0] of row){const q=BigInt(q0),a=BigInt(a0);if(q<2n||q>=n||qs.has(q0)||!Number.isSafeInteger(e)||e<1)throw Error("bad factor witness");qs.add(q0);check(q0);
    F*=q**BigInt(e);if((n-1n)%F!==0n||powP(a,n-1n,n)!==1n||gcdP(powP(a,(n-1n)/q,n)-1n,n)!==1n)throw Error("failed Pocklington condition");}
   if(!rejectsTwoFactors(n,F))throw Error("two-factor exclusion unavailable");}seen.add(v);}
 for(const v of data.done)check(v);return seen.size;
}
if(typeof module!=="undefined")module.exports={construct,verifyPocklington};
