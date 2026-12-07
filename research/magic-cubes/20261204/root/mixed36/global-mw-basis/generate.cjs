function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}
function boundHeights(){
 const k=4222483867n,N=k*216n,b=-432n*k*k,Ms=[342n,5208n,618n,11742n,12696n,15000n];let rows=[];
 for(const M of Ms){let u=N,v=3n*M,g=gcdBig(u,v);u/=g;v/=g;
  const first=[u.toString(),v.toString()];
  for(let j=0;j<3;j++){const a=u**4n-8n*b*u*v**3n,c=4n*v*(u**3n+b*v**3n),g=gcdBig(a,c);u=a/g;v=c/g;if(u<=0n||v<=0n)throw Error("unexpected sign");}
  const bits=(u>v?u:v).toString(2).length;
  // hhat(P) < ((bits*0.7)/2+0.28)/64.
  rows.push({M:Number(M),first,bits,upper:(bits*.35+.28)/64});
 }return rows;
}function saturatePrime(ell,cap=200){
 const N=912056515272n,vals=[342n,5208n,618n,11742n,12696n,15000n],G=vals.map(m=>{const h=3n*m*(4n*N-m**3n),v=rootFloor(h,2);if(v*v!==h)throw Error("square");return [12n*N,m,12n*N*v,m*m];});
 const basis=[],evidence=[];let tested=0;
 const pos=(x,q)=>(x%q+q)%q;
 function inv(x,q){let a=pos(x,q),b=q,u=1,v=0;while(b){const k=Math.floor(a/b);[a,b]=[b,a-k*b];[u,v]=[v,u-k*v];}if(a!==1)throw Error("nonunit");return pos(u,q);}
 function prime(q){if(q%2===0)return q===2;for(let d=3;d*d<=q;d+=2)if(q%d===0)return false;return q>1;}
 for(let j=1;tested<cap&&basis.length<6;j++){const mult=6*j,p=mult*ell-1;if(p>=2**26)throw Error("finite-field numerical range exhausted");if(!prime(p)||N%BigInt(p)===0n)continue;tested++;const mod=x=>pos(x,p),f=x=>Number(x%BigInt(p));
  function add(P,Q){if(!P)return Q;if(!Q)return P;const [x,y]=P,[u,v]=Q;if(x===u&&mod(y+v)===0)return null;
   const s=x===u?mod(mod(3*(x*x%p))*inv(2*y,p)):mod((v-y)*inv(u-x,p)),X=mod(s*s-x-u);return [X,mod(s*(x-X)-y)];}
  function times(P,m){let T=null;while(m){if(m%2)T=add(T,P);m=Math.floor(m/2);if(m)P=add(P,P);}return T;}
  const n=f(N),B=mod(-432*(n*n%p)),raw=G.map(([a,b,c,d])=>[mod(f(a)*inv(f(b),p)),mod(f(c)*inv(f(d),p))]);for(const [x,y] of raw)if(mod(y*y)!==mod(x*x%p*x+B))throw Error("bad reduction");
  const T=raw.map(X=>times(X,mult)),gen=T.find(q=>q);if(!gen)continue;const logs=new Map([["O",0]]);let V=gen;for(let i=1;i<ell;i++){if(!V||logs.has(V.join(",")))throw Error("early order");logs.set(V.join(","),i);V=add(V,gen);}if(V!==null)throw Error("wrong order");
  const row=T.map(Q=>logs.get(Q?Q.join(","):"O"));if(row.some(x=>x===undefined))throw Error("noncyclic image");let v=row.slice();
  for(const [i,B] of basis){let t=v[i];if(t)v=v.map((x,j)=>pos(x-t*B[j],ell));}
  const pivot=v.findIndex(x=>x!==0);if(pivot>=0){const u=inv(v[pivot],ell);v=v.map(x=>x*u%ell);for(const pair of basis){let t=pair[1][pivot];pair[1]=pair[1].map((x,j)=>pos(x-t*v[j],ell));}
   basis.push([pivot,v]);basis.sort((a,b)=>a[0]-b[0]);evidence.push({p,generator:gen,row});}
 }return {ell,tested,rank:basis.length,evidence};
}function threeSignatures(){
 const N=912056515272n,ms=[342n,5208n,618n,11742n,12696n,15000n],G=ms.map(m=>{const value=3n*m*(4n*N-m**3n),s=rootFloor(value,2);if(s*s!==value)throw Error("not square");return [12n*N,m,12n*N*s,m*m];});
 let live=Array.from({length:729},(_,i)=>i);const receipt=[];
 for(const p of primeList(1200)){if(p<5||N%BigInt(p)===0n||G.some(P=>P[1]%BigInt(p)===0n||P[3]%BigInt(p)===0n))continue;
 const mod=t=>(t%p+p)%p,inv=new Int32Array(p);inv[1]=1;for(let i=2;i<p;i++)inv[i]=p-(Math.floor(p/i)*inv[p%i])%p;
 const n=Number(N%BigInt(p)),B=mod(-432*n*n),P=G.map(([a,b,c,d])=>mod(Number(a%BigInt(p))*inv[Number(b%BigInt(p))])*p+mod(Number(c%BigInt(p))*inv[Number(d%BigInt(p))]));
 function add(U,V){if(U===-1)return V;if(V===-1)return U;const x=Math.floor(U/p),y=U%p,z=Math.floor(V/p),w=V%p;if(x===z&&mod(y+w)===0)return -1;const l=x===z?mod(3*x*x*inv[mod(2*y)]):mod((w-y)*inv[mod(z-x)]),X=mod(l*l-x-z);return X*p+mod(l*(x-X)-y);}
 const yRoots=new Map();for(let y=0;y<p;y++){const v=y*y%p;if(!yRoots.has(v))yRoots.set(v,[]);yRoots.get(v).push(y);}
 let size=1;const threes=new Set([-1]);for(let x=0;x<p;x++){const ys=yRoots.get(mod(x*x%p*x+B));if(!ys)continue;size+=ys.length;for(const y of ys){const T=x*p+y;threes.add(add(T,add(T,T)));}}
 if(size%3)continue;
 const multiples=P.map(v=>[-1,v,add(v,v)]);const next=live.filter(i=>{let z=-1;for(const a of multiples){z=add(z,a[i%3]);i=Math.floor(i/3);}return threes.has(z);});
 if(next.length<live.length)receipt.push({p,size,triple_image:threes.size,reduced_generators:P.map(v=>[Math.floor(v/p),v%p]),input:live.length,survivors:next});
 live=next;if(live.length===1)break;
 }return {receipt,live};
}
const heights=boundHeights();if(heights.some(r=>35*r.bits+28>=25600))throw Error("generator height bound");
const tests=primeList(113).filter(p=>p>=5).map(p=>saturatePrime(p,45));if(tests.some(t=>t.rank!==6))throw Error("unresolved prime");
const three=threeSignatures();if(three.live.join()!=="0")throw Error("three-saturation");
console.log(JSON.stringify({heights,tests,three},null,2));
