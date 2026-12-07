"use strict";
function run(){
 const p=3,mod=(i,n)=>(i%n+n)%n,sum=a=>a.reduce((s,v)=>s+v,0n);
 function conv(a,b,G){const C=Array(G?9:3).fill(0n);for(let i=0;i<C.length;i++)for(let j=0;j<C.length;j++){
  const k=G?mod(i%3+j%3,3)+3*mod(Math.floor(i/3)+Math.floor(j/3),3):mod(i+j,3);C[k]+=a[i]*b[j];}return C;}
 function inv(a,G){const c=Array(a.length).fill(0n);for(let i=0;i<a.length;i++)c[G?mod(-(i%3),3)+3*mod(-Math.floor(i/3),3):mod(-i,3)]=a[i];return c;}
 function pow(a,n,G){let z=Array(a.length).fill(0n);z[0]=1n;for(let j=n;j;j=Math.floor(j/2)){if(j%2)z=conv(z,a,G);a=conv(a,a,G);}return z;}
 const en=a=>sum(a.map(v=>v*v));let rows=0,need=0,unif=0,pos=0,strong=0,rough=0;
 for(const l of [12,20,28])for(let i=1;i<=7;i++)for(let j=1;j<=7;j++){
  const scale=1n<<66n,V=[i,j,(i+3*j)%7+1].map(n=>BigInt(n)*scale),s=sum(V),M=Array(9).fill(0n);
  for(let z=0;z<3;z++){const a=mod((i%3)*z+2,3);M[z+3*a]+=V[z]-(z===1?1n:0n);if(z===1)M[z+3*mod(a+1,3)]++;}
  const C=en(pow(V,2*l,false)),correct=en(pow(M,2*l,true));if(!(correct<C)||((C-correct)<<43n)>C)throw Error('imperfect row');
  const w=conv(pow(V,l/2,false),pow(inv(V,false),l/2,false),false),m=conv(pow(M,l/2,true),pow(inv(M,true),l/2,true),true);
  if(en(conv(w,w,false))!==C||en(conv(m,m,true))!==correct)throw Error('signed block transfer');rows++;
  const [a,b,c]=V,A=a*a+b*b+c*c-a*b-b*c-c*a;if(A)rough++;if(4n*A>s*s){need++;continue;}
  for(let d=0;d<3;d++)for(let x=0;x<3;x++){const u=w[x]-w[(x+d)%3],y=u<0n?-u:u;if(y*(2n**BigInt(l))>4n*s**BigInt(l))throw Error('Fourier tail');unif++;if(y)pos++;}
  const osc=w.reduce((a,b)=>a>b?a:b)-w.reduce((a,b)=>a<b?a:b);if(osc*(1n<<20n)<3n*s**BigInt(l))strong++;}
 return {trueMarkedRows:rows,signedConvolutionIdentities:rows,nonconstantPhysicalRows:rough,rowsWithStrongRawFrequency:need,uniformTailChecks:unif,strictlyPositivePhysicalVariations:pos,casesBelowOnePartPerMillion:strong};}
if(typeof module!=="undefined")console.log(JSON.stringify(run(),null,2));
