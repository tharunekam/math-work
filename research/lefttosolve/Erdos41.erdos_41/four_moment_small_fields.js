'use strict';
// All finite residual cases for four-moment Freiman-five; no field package is required.
const mod=(a,p)=>(a%p+p)%p;
function prime(x){for(let d=2;d*d<=x;d++)if(x%d===0)return false;return x>=2;}
function residual(){
 const rows=[];
 for(let p=7;p<=997;p+=2)if(prime(p))for(let n=1,q=p;q<=921600;n++,q*=p){
  const ex=[5];for(let j=1;2*j<=n;j++)ex.push(1+p**j);
  const loss=ex.reduce((v,m)=>v+m-5+Math.floor(m/5),0);
  let qn=BigInt(q),fall=1n;for(let i=0;i<5;i++)fall*=qn-BigInt(i);
  if(fall<=120n*qn**4n*BigInt(loss))rows.push({p,n,q,ex});
 }
 return rows;
}
function field(p,n){
 const q=p**n,digits=x=>Array.from({length:n},(_,i)=>Math.floor(x/p**i)%p);
 let poly=Array(n).fill(0);if(n>1){
  let ok=false;
  for(let k=1;k<q&&!ok;k++){
   poly=digits(k);ok=true;
   for(let x=0;x<p&&ok;x++){let v=1;for(let i=n-1;i>=0;i--)v=mod(v*x+poly[i],p);if(!v)ok=false;}
   if(n===4&&ok){for(let a=0;a<p&&ok;a++)for(let b=0;b<p&&ok;b++){const r=[...poly,1];for(let i=4;i>=2;i--){r[i-1]-=a*r[i];r[i-2]-=b*r[i];}if(!mod(r[0],p)&&!mod(r[1],p))ok=false;}}
  }
  if(!ok||n>4)throw Error('field polynomial unavailable');
 }
 const ds=Array.from({length:q},(_,i)=>digits(i)),pack=a=>a.reduceRight((v,x)=>v*p+mod(x,p),0);
 const add=n===1?(a,b)=>(a+b)%p:n===2?(a,b)=>(a%p+b%p)%p+p*((Math.floor(a/p)+Math.floor(b/p))%p):(a,b)=>pack(ds[a].map((v,i)=>v+ds[b][i]));
 const neg=n===1?a=>(p-a)%p:a=>pack(ds[a].map(x=>-x));
 const mul=n===1?(a,b)=>a*b%p:n===2?(x,y)=>{let a=x%p,b=Math.floor(x/p),c=y%p,d=Math.floor(y/p),z=b*d;return mod(a*c-poly[0]*z,p)+p*mod(a*d+b*c-poly[1]*z,p);}:(x,y)=>{const c=Array(2*n-1).fill(0);for(let i=0;i<n;i++)for(let j=0;j<n;j++)c[i+j]+=ds[x][i]*ds[y][j];for(let i=2*n-2;i>=n;i--)for(let j=0;j<n;j++)c[i-n+j]-=c[i]*poly[j];return pack(c.slice(0,n));};
 const pow=(x,m)=>{let v=1;while(m){if(m%2)v=mul(v,x);x=mul(x,x);m=Math.floor(m/2);}return v;};
 return {poly,add,neg,mul,pow};
}
function audit(row){
 const {p,n,q,ex}=row,F=field(p,n),{poly,add,neg,mul,pow}=F;
 const sums=(b,k)=>b.reduce((v,x)=>add(v,pow(x,k)),0);
 if(q===7){
  const bins=new Map(),a=[];let ct=0;
  function go(i){if(a.length===5){ct++;const k=[1,2,3,4].map(j=>sums(a,j)).join(',');if(bins.has(k))throw Error('unexpected F7 collision');bins.set(k,true);return;}for(let x=i;x<q;x++){a.push(x);go(x);a.pop();}}go(0);
  return {p,n,q,irreducible:poly,all_five_multisets:ct,distinct_signatures:bins.size};
 }
 let state=(0x81ab3417^q)>>>0,random=()=>Math.floor(((state=(Math.imul(1664525,state)+1013904223)>>>0)/4294967296)*q);
 for(let trial=1;trial<20000;trial++){
  const A=Array.from({length:5},random).sort((a,b)=>a-b);
  let f=[1];for(const a of A){const g=Array(f.length+1).fill(0);for(let i=0;i<f.length;i++){g[i]=add(g[i],mul(neg(a),f[i]));g[i+1]=add(g[i+1],f[i]);}f=g;}
  const ds=[f];for(let i=1;i<=5;i++)ds.push(ds.at(-1).slice(1).map((c,j)=>mul((j+1)%p,c)));
  const ev=(v,x)=>v.reduceRight((a,b)=>add(mul(a,x),b),0),bins=new Map();
  for(let x=0;x<q;x++){
   const z=ev(f,x);if(!z)continue;let a=1;while(a<5&&ev(ds[a],x)===0)a++;
   const b=bins.get(z)||[];for(let i=0;i<a;i++)b.push(x);bins.set(z,b);
  }
  for(const B of bins.values())if(B.length===5){
   const delta=ex.map(j=>add(sums(A,j),neg(sums(B,j))));if(delta.includes(0))continue;
   if([1,2,3,4].some(j=>sums(A,j)!==sums(B,j)))throw Error('invalid relation');
   return {p,n,q,irreducible:poly,trial,A,B,ex,delta};
  }
 }
 return {p,n,q,unresolved:true};
}
function run(){return residual().map(audit);}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
