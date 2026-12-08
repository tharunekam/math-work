// Prove restrictions on physical coordinates by exact integer row operations.
export function geomExact(T,eq,label){
 const n=T.length, coords=Array.from({length:n},()=>[0n,0n]), basis=[];
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
 function primitive(row){let m=0n;for(const q of row)m=gcd(m,q);if(m>1n)for(let j=0;j<row.length;j++)row[j]/=m;return row;}
 function insert(B,r){for(let i=0;i<r.length;i++)if(r[i]){
   const old=B[i];if(!old){B[i]=primitive(r);return;}
   const a=old[i],b=r[i];for(let j=i;j<r.length;j++)r[j]=a*r[j]-b*old[j];primitive(r);
 }}
 const add=(a,b)=>(a%5+b%5)%5+5*(((a/5|0)+(b/5|0))%5),neg=x=>(5-x%5)%5+5*((5-(x/5|0))%5);
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(a!==b)for(let c=b+1;c<n;c++)if(c!==a){
  const d=T.indexOf(add(add(T[b],T[c]),neg(T[a])));if(d<=a)continue;
  const x=add(T[b],neg(T[a])),y=add(T[c],neg(T[a]));if(((x%5)*(y/5|0)-(y%5)*(x/5|0))%5===0)continue;
  if(!eq(a,b,c,d)||!eq(a,c,b,d))continue;const r=Array(n-1).fill(0n);
  for(const [i,v] of [[a,1n],[b,-1n],[c,-1n],[d,1n]])if(i)r[i-1]+=v;insert(basis,r);
 }
 const free=[];for(let i=0;i<n-1;i++)if(!basis[i])free.push(i);
 if(free.length<2)return {bad:'collinear'};if(free.length>2)return {bad:null,free:free.length};
 // Produce an integer vector spanning the chosen free-coordinate direction.
 function kernel(B,v,N){const x=Array(N).fill(0n);x[v]=1n;
 for(let i=N-1;i>=0;i--)if(B[i]){const a=B[i][i];let r=0n;for(let j=i+1;j<N;j++)r+=x[j]*B[i][j];for(let j=0;j<N;j++)x[j]*=a;x[i]=-r;primitive(x);}return x;}
 for(let j=0;j<2;j++){const x=kernel(basis,free[j],n-1);for(let i=1;i<n;i++)coords[i][j]=x[i-1];}
 const gram=[],first=new Map(),ab=coords.map((p,i)=>coords.map((q,j)=>{let x=p[0]-q[0],y=p[1]-q[1];return [x*x,2n*x*y,y*y];}));
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){const h=label(i,j);if(h===null)continue;const z=ab[i][j];if(first.has(h))insert(gram,z.map((u,k)=>u-first.get(h)[k]));else first.set(h,z);}
 const gf=[0,1,2].filter(i=>!gram[i]);if(!gf.length)return {bad:'zeroGram'};if(gf.length>1)return {bad:null,dim:gf.length};
 const g=kernel(gram,gf[0],3);if(g[0]*g[2]-g[1]*g[1]<=0n)return {bad:'indefinite',g:g.map(String)};
 const lens=ab.map(row=>row.map(z=>z.reduce((a,b,k)=>a+b*g[k],0n)));
 let e=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)if(lens[i][j]===lens[i][k]&&lens[i][j]===lens[j][k])e++;
 const L=new Set();for(let i=0;i<n;i++)for(let j=0;j<i;j++){if(!lens[i][j])return {bad:'coincidence'};L.add(lens[i][j]);}
 return {bad:e?'equilateral':null,g:g.map(String),distinct:L.size,triangles:e};
}
