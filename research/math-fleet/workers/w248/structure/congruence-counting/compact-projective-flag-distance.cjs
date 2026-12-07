'use strict';
function torusDistancesCompact(n,cap){
 if(!Number.isInteger(n)||n<3||n>5000||!Number.isInteger(cap)||cap<3)throw Error('invalid modulus or depth');
 const mod=(x,m)=>(x%m+m)%m;
 function inverse(a,m){let p=1,r=0,u=a,v=m;while(v){const q=Math.floor(u/v);[u,v]=[v,u-q*v];[p,r]=[r,p-q*r];}return u===1?mod(p,m):0;}
 const inv=Uint16Array.from({length:n},(_,u)=>inverse(u,n)),factors=[];let x=n,L=1;
 for(let p=2;p<=x;p++){if(x%p)continue;let m=1;while(x%p===0){m*=p;x/=p;}const rad=m+m/p,h=n/m;
  factors.push({p,m,rad,crt:h*inverse(h%m,m),inv:Uint16Array.from({length:m},(_,u)=>inverse(u,m))});L*=rad;
 }
 const line=new Uint16Array(n*n),scale=new Uint16Array(n*n);line.fill(65535);
 for(let a=0;a<n;a++)for(let b=0;b<n;b++){let id=0,w=0,ok=true;
  for(const f of factors){const u=a%f.m,v=b%f.m;if(f.inv[u]){id=id*f.rad+v*f.inv[u]%f.m;w+=f.crt*u;}
   else if(f.inv[v]){id=id*f.rad+f.m+(u*f.inv[v]%f.m)/f.p;w+=f.crt*v;}else{ok=false;break;}
  }if(ok){const i=a*n+b;line[i]=id;scale[i]=w%n;if(!inv[w%n])throw Error('nonunit scale');}
 }
 const K=Math.ceil(cap/2);let a=0,b=1;for(let i=0;i<K+4;i++)[a,b]=[b,a+b];const N=2*a-6;
 if(!Number.isSafeInteger(N)||N>20000000)throw Error('halfword capacity');
 if(L*L>0xffffffff||L>=65535||K>=128)throw Error('flag packing');
 const flags=new Uint32Array(N),scales=new Uint32Array(N),depth=new Uint8Array(N);
 let count=0;function add(A,r){if(r>K)return;const [a,b,c,d]=A,t=mod(a,n)*n+mod(b,n),z=mod(c,n)*n+mod(d,n),u=line[t],v=line[z];
  if(u===65535||v===65535||u===v)throw Error('invalid projective flags');const j=count++;
  flags[j]=Math.min(u,v)*L+Math.max(u,v);scales[j]=scale[t]+65536*scale[z];depth[j]=r+(u>v?128:0);
 }
 const S=([a,b,c,d])=>[b,-a,d,-c],T=([a,b,c,d],e)=>[a,b+e*a,c,d+e*c];
 function visit(A,r,e){if(r>=K)return;const B=T(A,e),C=S(B);add(B,r+1);add(C,r+2);visit(B,r+1,e);
  if(r+2>K)return;const X=T(C,e),Y=S(X);add(Y,r+2);add(X,r+3);visit(Y,r+2,-e);}
 const I=[1,0,0,1];add(I,0);add(S(I),1);visit(I,0,1);visit(I,0,-1);if(count!==N)throw Error('halfword census');
 const diag=new Uint8Array(1+Math.floor(n/2)),anti=new Uint8Array(diag.length);diag.fill(255);anti.fill(255);diag[1]=0;
 const put=(d,i,k)=>{i=Math.min(i,n-i);if(k<d[i])d[i]=k;};let equalTests=0,swapTests=0;
 // Partition records by their unordered two-row flag key. Order within a key is immaterial.
 function swap(i,j){let t=flags[i];flags[i]=flags[j];flags[j]=t;t=scales[i];scales[i]=scales[j];scales[j]=t;t=depth[i];depth[i]=depth[j];depth[j]=t;}
 const highCount=(Math.floor((L*L-1)/65536)+1),high=new Uint32Array(highCount+1);
 for(const k of flags)high[(k>>>16)+1]++;
 for(let i=1;i<=highCount;i++)high[i]+=high[i-1];const head=high.slice();
 for(let b=0;b<highCount;b++)while(head[b]<high[b+1]){const i=head[b],other=flags[i]>>>16;if(other===b)head[b]++;else swap(i,head[other]++);}
 const freq=new Uint32Array(65536),beg=new Uint32Array(65536),next=new Uint32Array(65536),keys=new Uint16Array(65536);
 for(let b=0;b<highCount;b++){let nk=0;
  for(let i=high[b];i<high[b+1];i++){const k=flags[i]&65535;if(!freq[k]++)keys[nk++]=k;}
  let off=high[b];for(let p=0;p<nk;p++){const k=keys[p];beg[k]=off;next[k]=off;off+=freq[k];}
  for(let p=0;p<nk;p++){const k=keys[p],end=beg[k]+freq[k];
   while(next[k]<end){const i=next[k],other=flags[i]&65535;if(other===k)next[k]++;else swap(i,next[other]++);}
  }
  for(let p=0;p<nk;p++){const k=keys[p],end=beg[k]+freq[k];
   for(let i=beg[k];i<end;i++)for(let j=i+1;j<end;j++){
    const d=(depth[i]&127)+(depth[j]&127);if(d>cap)continue;
    if((depth[i]^depth[j])&128){const [f,g]=depth[i]<128?[i,j]:[j,i];swapTests++;put(anti,(scales[f]>>>16)*inv[scales[g]&65535]%n,d);}
    else{equalTests++;const z=(scales[i]&65535)*inv[scales[j]&65535]%n;put(diag,z,d);put(diag,inv[z],d);}
   }freq[k]=0;
  }
 }
 const rows=[];for(let z=1;2*z<=n;z++)if(inv[z])rows.push([z,diag[z]===255?null:diag[z],anti[z]===255?null:anti[z]]);
 return {n,cap,halfRadius:K,halfwords:N,lineCount:L,equalTests,swapTests,rows};
}
if(require.main===module)console.log(JSON.stringify(torusDistancesCompact(Number(process.argv[2]),Number(process.argv[3]))));
module.exports={torusDistancesCompact};
