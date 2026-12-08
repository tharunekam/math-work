"use strict";
function modProduct(a,b,p){if(p<=94906265)return a*b%p;const lo=b%32768,hi=Math.floor(b/32768);return (a*lo+(a*hi%p)*32768)%p;}
function modularPower(a,n,p){let z=1;while(n){if(n%2)z=modProduct(z,a,p);a=modProduct(a,a,p);n=Math.floor(n/2);}return z;}
function primeCheck(n){if(n<2)return false;for(let q=2;q*q<=n;q++)if(n%q===0)return false;return true;}
function exactPacked(a,b,bound){
 const p=a.length,width=Math.ceil(Math.log2(bound+1)/4);
 function encode(z){const digits=[0,1,2].map(x=>x.toString(16).padStart(width,"0")),chunks=[];
  for(let end=z.length;end>0;end-=4096){const part=[];for(let i=end-1;i>=Math.max(0,end-4096);i--)part.push(digits[z[i]]);chunks.push(part.join(""));}
  return BigInt("0x"+chunks.join(""));}
 const hex=(encode(a)*encode(b)).toString(16).padStart((2*p-1)*width,"0"),out=new Uint32Array(p);
 for(let j=0;j<2*p-1;j++){const hi=hex.length-j*width;out[j%p]+=parseInt(hex.slice(hi-width,hi),16);}
 return out;
}
function frequency(v,inverse,q,g){
 const a=v.slice(),n=a.length;for(let i=1,j=0;i<n;i++){let b=n>>1;for(;j&b;b>>=1)j^=b;j^=b;if(i<j)[a[i],a[j]]=[a[j],a[i]];}
 for(let L=2;L<=n;L*=2){const root=modularPower(g,(q-1)/L,q),w=inverse?modularPower(root,q-2,q):root;
  for(let s=0;s<n;s+=L){let t=1;for(let j=s;j<s+L/2;j++){const z=modProduct(a[j+L/2],t,q),u=a[j],sum=u+z,dif=u-z;
    a[j]=sum>=q?sum-q:sum;a[j+L/2]=dif<0?dif+q:dif;t=modProduct(t,w,q);}}}
 if(inverse){const k=modularPower(n,q-2,q);for(let i=0;i<n;i++)a[i]=modProduct(a[i],k,q);}return a;
}
function ordinaryAndSquared(support,mode,p,binet){
 const D=support.reduce((a,b)=>a*b,1),n=D*mode,A=[new Uint8Array(p),new Uint8Array(p)],B=Array.from({length:6},()=>new Uint8Array(p));
 if(!primeCheck(p)||p%5!==1&&p%5!==4||(p-1)%(2*n)||!Number.isSafeInteger(p*p))throw Error("event prime");
 let x=0,y=1,c,alpha,beta,ci;if(binet){c=1;while(c*c%p!==5)c++;ci=modularPower(c,p-2,p);alpha=((1+c)*((p+1)/2))%p;beta=(1-alpha+p)%p;
  const gamma=alpha*alpha%p;if(modularPower(gamma,n,p)!==1||[...support,...mode===3?[3]:[]].some(q=>modularPower(gamma,n/q,p)===1))throw Error("order");}
 for(let i=0;i<6*D;i++){const j=i%6;let f=x;
  if(binet){f=((modularPower(alpha,i,p)-modularPower(beta,i,p))*ci%p+p)%p;}
  else {const next=(x+y)%p;x=y;y=next;}
  if(j===2||j===4){const row=A[j===2?0:1];if(++row[f]!==1)throw Error("ordinary collision");}
  if(++B[j][f*f%p]>2)throw Error("squared multiplicity");
 }return {D,A,B};
}
function hull(points){const h=[];let best=-1;for(let a=points.length-1;a>=0;a--){const b=points[a];if(b>best){h.push([a,b]);best=b;}}h.reverse();
 const out=[];for(const v of h){while(out.length>1){const b=out[out.length-1],a=out[out.length-2];if((b[0]-a[0])*(v[1]-b[1])<(b[1]-a[1])*(v[0]-b[0]))break;out.pop();}out.push(v);}return out;}
function fullProfile(support,mode,p){
 const {D,A,B}=ordinaryAndSquared(support,mode,p,false),v=ordinaryAndSquared(support,mode,p,true);
 for(const [x,y] of [...A.map((z,h)=>[z,v.A[h]]),...B.map((z,j)=>[z,v.B[j]])])if(x.some((a,i)=>a!==y[i]))throw Error("Binet spectrum");
 const n=2**Math.ceil(Math.log2(2*p-1));let q=n+1;while(!primeCheck(q)||q<=D){q+=n;if(q>2147483647)throw Error("transform range");}
 let g=2;while(modularPower(g,(q-1)/2,q)===1)g++;
 const pad=a=>{const z=new Uint32Array(n);z.set(a);return z;},fa=A.map(a=>frequency(pad(a),false,q,g)),phases=[],saved=new Map(),sameOrd=A[0].every((x,i)=>x===A[1][i]);
 for(let j=0;j<6;j++){const group=mode===1?0:Number(j%3!==0),prior=saved.get(group),both=[];
  if(prior){const e=i=>i%2?-1:1,shift=((2*(e(prior.j)-e(j))*modularPower(5,p-2,p)%p)+p)%p;
   for(let i=0;i<p;i++)if(B[j][(i+shift)%p]!==B[prior.j][i])throw Error("squared class translation");
   for(const counts of prior.both){const z=new Uint32Array(p);for(let i=0;i<p;i++)z[(i+shift)%p]=counts[i];both.push(z);}
  }else{const fb=frequency(pad(v.B[j]),false,q,g);
  for(let h=0;h<2;h++){if(h===1&&sameOrd){both.push(both[0]);continue;}const prod=fa[h].map((a,i)=>modProduct(a,fb[i],q)),conv=frequency(prod,true,q,g),other=exactPacked(A[h],B[j],D);
   let total=0;for(let i=0;i<p;i++){if(other[i]!==conv[i]+(i+p<n?conv[i+p]:0))throw Error("exact convolution mismatch");total+=other[i];}
   if(total!==D*D)throw Error("sum of fiber sizes");both.push(other);}saved.set(group,{j,both});}
  const F=new Int32Array(D+1).fill(-1);let a=0,b=0,t=0;const witness=[0,0,0];
  for(let i=0;i<p;i++){const x=both[0][i],y=both[1][i];F[x]=Math.max(F[x],y);
   if(x>a){a=x;witness[0]=i;}if(y>b){b=y;witness[1]=i;}if(x+y>t){t=x+y;witness[2]=i;}}
  phases.push({phase:j,side:[a,b],joint:t,witness,frontier:hull(F)});
 }return {support,mode,prime:String(p),D,phases,ordered_pairs_per_method:12*D*D};
}
module.exports={fullProfile,ordinaryAndSquared,exactPacked,hull};
if(require.main===module){const fs=require("node:fs"),path=require("node:path");
 for(const f of process.argv.slice(2)){const z=JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
 if(JSON.stringify(fullProfile(z.support,z.mode,Number(z.prime)))!==JSON.stringify(z))throw Error("profile replay");console.log(z.prime,z.ordered_pairs_per_method);}}
