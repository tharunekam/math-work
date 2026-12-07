'use strict';
function torusDistances(n,cap){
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
 const head=new Uint32Array(L*L),next=new Uint32Array(N+1),u=new Uint16Array(N+1),v=new Uint16Array(N+1),dist=new Uint8Array(N+1);
 let count=0;function add(A,r){if(r>K)return;const j=++count,[a,b,c,d]=A,t=mod(a,n)*n+mod(b,n),z=mod(c,n)*n+mod(d,n),i=line[t]*L+line[z];
  if(line[t]===65535||line[z]===65535||line[t]===line[z])throw Error('invalid projective flags');
  u[j]=scale[t];v[j]=scale[z];dist[j]=r;next[j]=head[i];head[i]=j;
 }
 const S=([a,b,c,d])=>[b,-a,d,-c],T=([a,b,c,d],e)=>[a,b+e*a,c,d+e*c];
 function visit(A,r,e){if(r>=K)return;const B=T(A,e),C=S(B);add(B,r+1);add(C,r+2);visit(B,r+1,e);
  if(r+2>K)return;const X=T(C,e),Y=S(X);add(Y,r+2);add(X,r+3);visit(Y,r+2,-e);}
 const I=[1,0,0,1];add(I,0);add(S(I),1);visit(I,0,1);visit(I,0,-1);if(count!==N)throw Error('halfword census');
 const diag=new Uint8Array(1+Math.floor(n/2)),anti=new Uint8Array(diag.length);diag.fill(255);anti.fill(255);diag[1]=0;
 const put=(d,i,k)=>{i=Math.min(i,n-i);if(k<d[i])d[i]=k;};let equalTests=0,swapTests=0;
 for(let i=0;i<head.length;i++){if(!head[i])continue;const top=Math.floor(i/L),bottom=i%L,swap=head[bottom*L+top];
  for(let j=head[i];j;j=next[j]){
   for(let h=next[j];h;h=next[h]){const s=dist[j]+dist[h];if(s>cap)continue;equalTests++;
    const z=u[j]*inv[u[h]]%n;put(diag,z,s);put(diag,inv[z],s);
   }
   if(top>=bottom)continue;
   for(let h=swap;h;h=next[h]){const s=dist[j]+dist[h];if(s>cap)continue;swapTests++;put(anti,v[j]*inv[u[h]]%n,s);}
  }
 }
 const rows=[];for(let z=1;2*z<=n;z++)if(inv[z])rows.push([z,diag[z]===255?null:diag[z],anti[z]===255?null:anti[z]]);
 return {n,cap,halfRadius:K,halfwords:N,lineCount:L,equalTests,swapTests,rows};
}
if(require.main===module)console.log(JSON.stringify(torusDistances(Number(process.argv[2]),Number(process.argv[3]))));
module.exports={torusDistances};
