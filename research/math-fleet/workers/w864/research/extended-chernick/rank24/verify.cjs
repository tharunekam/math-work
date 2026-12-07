'use strict';
function calculate(rank) {
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
 function fraction(a,b=1n){const g=gcd(a,b);return [a/g,b/g];}
 const minus=(a,b)=>fraction(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
 const multiply=(a,b)=>fraction(a[0]*b[0],a[1]*b[1]);
 function sqrt(n){if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}}
 const scale=1n<<BigInt(rank-4),slopes=[6n,12n,...Array.from({length:rank-2},(_,i)=>18n<<BigInt(i))].map(v=>v*scale);
 let F=[1n];for(const slope of slopes){const next=Array(F.length+1).fill(0n);for(let i=0;i<F.length;i++){next[i]+=F[i];next[i+1]+=slope*F[i];}F=next;}F[0]--;
 const d=rank/2,Q=Array(d+1),lead=sqrt(F[rank]);if(lead**2n!==F[rank])throw Error('leading square');
 Q[d]=[lead,1n];
 for(let j=1;j<=d;j++){
   let remaining=fraction(F[rank-j]);for(let i=1;i<j;i++)remaining=minus(remaining,multiply(Q[d-i],Q[d-j+i]));
   Q[d-j]=fraction(remaining[0],2n*lead*remaining[1]);
 }
 const D=Q.reduce((v,t)=>v*t[1]/gcd(v,t[1]),1n),R=Q.map(([v,b])=>v*(D/b)),U=F.map(v=>v*D*D);
 for(let i=0;i<=d;i++)for(let j=0;j<=d;j++)U[i+j]-=R[i]*R[j];
 if(U.slice(d).some(v=>v!==0n))throw Error('residual degree');
 const g=R.slice(1).reduce(gcd,D),r=(R[0]%g+g)%g,dist=r<g-r?r:g-r;
 if(!dist)throw Error('root lattice has zero separation');
 const sum=a=>a.reduce((v,z)=>v+abs(z),0n);
 const T=[2n,2n*sum(R.slice(0,-1))/R[d]+2n,2n*sum(U)/(R[d]*dist)+2n].reduce((x,y)=>x>y?x:y);
 const moduli=[256,243,5,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197,229,233,241,257,269,277];
 const rows=[];
 for(let alpha=0;alpha<4;alpha++)for(let beta=0;beta<4;beta++){
   const s=2n**BigInt(alpha)*3n**BigInt(beta),top=sqrt(sqrt((T-1n)/s));
   const tables=moduli.map(p=>{
     const m=BigInt(p),sm=Number(s%m),J=F.slice(1).map(v=>Number(v%m)),quartic=new Uint8Array(p),allow=new Uint8Array(p);
     const fourth=v=>((v*v%p)**2)%p;
     for(let y=0;y<p;y++)quartic[fourth(y)]=1;
     for(let z=0;z<p;z++){const t=sm*fourth(z)%p;let v=0;for(let i=J.length-1;i>=0;i--)v=(v*t+J[i])%p;allow[z]=quartic[v*sm%p];}
     return{p,allow,size:allow.reduce((a,b)=>a+b,0)};
   }).sort((a,b)=>a.size/a.p-b.size/b.p);
   const zero=tables.find(t=>!t.size);if(zero){rows.push({s:String(s),top:String(top),obstruction:zero.p});continue;}
   // If a modular table permits only zero, its coprime modulus divides x.
   // Reduce the coordinate before converting any loop index to a Number.
   const forced=tables.filter(t=>t.size===1 && t.allow[0]===1);
   const stride=forced.reduce((prod,t)=>prod*BigInt(t.p),1n);
   const yMax=top/stride;
   if(yMax>BigInt(Number.MAX_SAFE_INTEGER))throw Error('reduced integer bound exceeds exact wheel');
   const limit=Number(yMax),rest=[];let period=1,residues=[0];
   const reduced=tables.filter(t=>!forced.includes(t)).map(t=>{
     const step=Number(stride%BigInt(t.p));
     if(step===0)throw Error('modular factors must be coprime');
     return {...t,allow:Uint8Array.from(t.allow,(_,i)=>t.allow[i*step%t.p])};
   });
   for(const t of reduced){
     if(period*t.p>Number.MAX_SAFE_INTEGER||period*t.p>Math.max(1,limit)*2||residues.length*t.size>240000){rest.push(t);continue;}
     const next=[];for(const start of residues)for(let j=0;j<t.p;j++){const v=start+j*period;if(t.allow[v%t.p])next.push(v);}
     residues=next;period*=t.p;
   }
   let enumerated=0;const survivors=[],quartics=[];
   for(const rem of residues)for(let x=rem||period;x<=limit;x+=period){
     enumerated++;if(!rest.every(t=>t.allow[x%t.p]))continue;
     const originalX=BigInt(x)*stride;survivors.push(String(originalX));const param=s*originalX**4n,val=F.reduceRight((q,c)=>q*param+c,0n),root=sqrt(sqrt(val));
     if(root**4n===val)quartics.push([String(originalX),String(root)]);
   }
   rows.push({s:String(s),top:String(top),forced:forced.map(t=>t.p),stride:String(stride),yMax:String(yMax),period,residueCount:residues.length,enumerated,survivors,quartics});
 }
 return {rank,scale:String(scale),D:String(D),g:String(g),distance:String(dist),tailStarts:String(T),P:F.map(String),R:R.map(String),U:U.slice(0,d).map(String),rows};
}
module.exports = {calculate};
if (require.main === module) {
  const got = calculate(24);
  require('node:assert/strict').deepEqual(got, require('./verified.json'));
  console.log(JSON.stringify(got));
}
