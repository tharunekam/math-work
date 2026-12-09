'use strict';
const P=1009,mod=x=>(x%P+P)%P,inv=new Int16Array(P);for(let i=1;i<P;i++){let r=1,a=i,n=P-2;for(;n;n>>=1,a=a*a%P)if(n&1)r=r*a%P;inv[i]=r;}
function basis(m){
 const rows=Array(m),pivots=[];
 function add(input){const v=Int32Array.from(input,mod);for(let i=0;i<m;i++)if(v[i]){
  const old=rows[i];if(old){const f=v[i];for(let j=i;j<m;j++)v[j]=mod(v[j]-f*old[j]);}
  else {const u=inv[v[i]];for(let j=i;j<m;j++)v[j]=v[j]*u%P;rows[i]=v;pivots.push(i);return true;}
 }return false;}
 function kernel(){const free=[];for(let i=0;i<m;i++)if(!rows[i])free.push(i);
 const vectors=free.map(i=>{const v=new Int32Array(m);v[i]=1;for(let j=m-1;j>=0;j--)if(rows[j]){let sum=0;for(let k=j+1;k<m;k++)sum+=rows[j][k]*v[k];v[j]=mod(-sum);}return v;});return vectors;}
 return {rows,pivots,add,kernel};
}
function setup(n,word){
 const K=Math.max(...[...word].map(Number)),pair=Array.from({length:n+1},()=>new Uint8Array(n+1));let e=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pair[i][j]=pair[j][i]=Number(word[e++]);
 const keys=Array.from({length:K+1},()=>Array.from({length:K+1},()=>Array(K+1).fill(-1)));
 const tri=[];for(let a=1;a<=K;a++)for(let b=a;b<=K;b++)for(let c=b;c<=K;c++){const t=tri.length;tri.push([a,b,c]);for(const [x,y,z]of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])keys[x][y][z]=t;}
 const forms=new Map();
 function gram(i,j){const x=pair[0][i],y=pair[0][j],z=pair[i][j],k=(x*(K+1)+y)*(K+1)+z;
  if(!forms.has(k)){const f={};if(x)f[x]=(f[x]||0)+1;if(y)f[y]=(f[y]||0)+1;if(z)f[z]=(f[z]||0)-1;forms.set(k,Object.entries(f).filter(v=>v[1]).map(([a,b])=>[Number(a),b]));}return forms.get(k);}
 function minor(U,V){const c=new Int16Array(tri.length),a=U.map(i=>V.map(j=>gram(i,j)));
  for(const [j,k,l,s]of [[0,1,2,1],[1,2,0,1],[2,0,1,1],[0,2,1,-1],[2,1,0,-1],[1,0,2,-1]])
    for(const [x,r]of a[0][j])for(const [y,t]of a[1][k])for(const [z,v]of a[2][l])c[keys[x][y][z]]+=s*r*t*v;
  return c;}
 const triples=(v)=>{const arr=[];for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++)for(let k=j+1;k<v.length;k++)arr.push([v[i],v[j],v[k]]);return arr;};
 const verts=Array.from({length:n-1},(_,i)=>i+1),oldTrip=triples(verts),B=basis(tri.length);
 for(let i=0;i<oldTrip.length;i++)for(let j=0;j<=i;j++)B.add(minor(oldTrip[i],oldTrip[j]));
 return {K,pair,tri,vertices:verts,oldTrip,minor,basis:B,keys};
}
function verifiedKernel(z){
 const vs=z.basis.kernel(),rows=[];for(let i=0;i<z.oldTrip.length;i++)for(let j=0;j<=i;j++)rows.push(z.minor(z.oldTrip[i],z.oldTrip[j]));
 const out=[];for(const v of vs){let found=null;for(let d=1;d<=128;d++){const w=Array.from(v,x=>{let c=x*d%1009;return c>504?c-1009:c;});if(rows.every(r=>{let s=0;for(let i=0;i<w.length;i++)s+=r[i]*w[i];return s===0;})){found=w;break;}}
  if(!found)return null;out.push(found);
 }return out;
}
function initialVerdict(z){
 const K=verifiedKernel(z);if(K===null)return null;if(!K.length)return 'full-cubic-rank';
 for(let j=0;j<z.tri.length;j++)if(K.every(w=>w[j]===0))return 'required-cubic-zero';
 for(let a=1;a<=z.K;a++)for(let b=a;b<=z.K;b++)for(let c=b;c<=z.K;c++){
  const row=[];for(let m=0;m<8;m++){const u=a-(m&1?1:0),v=b-(m&2?1:0),w=c-(m&4?1:0);if(!u||!v||!w)continue;const sign=[0,3,5,6].includes(m)?1:-1;row.push([z.keys[u][v][w],sign]);}
  if(K.every(r=>row.reduce((s,[i,f])=>s+f*r[i],0)===0))return 'positive-gap-cubic-zero';
 }return null;
}
module.exports={setup,basis,verifiedKernel,initialVerdict};
if(require.main===module){const fs=require('node:fs'),data=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
 const rows=Array.isArray(data)?data:data.rows||[data];for(const r of rows){const n=Number(process.argv[3]||8);
  console.log(JSON.stringify({i:r.i,grades:r.words.map(word=>({word,rule:initialVerdict(setup(n,word))}))}));
 }}
