// Node.js 18+. The five inputs are PARI ell2cover primitive quartics for n=8782.
function verifyCovariants(n,jj,FC){
 const j=BigInt(jj),F=FC.map(BigInt),[a,b,c,d,e]=F,ea=-36n*j*j,eb=216n*j**3n*(24n*BigInt(n)-2n*j**3n+2n*j);
 const I=12n*a*e-3n*b*d+c*c,J=72n*a*c*e+9n*b*c*d-27n*a*d*d-27n*b*b*e-2n*c**3n;
 const gcd=(x,y)=>y?gcd(y,x%y):x<0n?-x:x;
 const sqrt=n=>{if(n<0n)throw Error("negative");if(n===0n)return 0n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let b=(a+n/a)/2n;if(b>=a)return a;a=b}};
 const common=gcd(-48n*ea,I);let su=sqrt((-48n*ea)/common),sv=sqrt(I/common);
 if(su*su*common!==-48n*ea||sv*sv*common!==I)throw Error("bad invariant I");
 if(-(su**3n)*J!==1728n*eb*sv**3n)su=-su;
 if(-(su**3n)*J!==1728n*eb*sv**3n)throw Error("bad invariant J");
 let G=[8n*a*c-3n*b*b,24n*a*d-4n*b*c,48n*a*e+6n*b*d-4n*c*c,24n*b*e-4n*c*d,8n*c*e-3n*d*d].map(x=>-su*x);
 let B=48n*sv;let g=G.reduce(gcd,B);G=G.map(v=>v/g);B/=g;
 const H=G.map((x,i)=>[x,-B*F[i],0n]);const mul=(a,b)=>{const c=[0n,0n,0n,0n,0n];for(let i=0;i<3;i++)for(let j=0;j<3;j++)c[i+j]+=a[i]*b[j];for(let k=4;k>=3;k--){c[k-2]-=ea*c[k];c[k-3]-=eb*c[k];}return c.slice(0,3);};
 const sc=(a,n)=>a.map(x=>x*n),sub=(a,b)=>a.map((x,i)=>x-b[i]),eq=(a,b)=>a.every((x,i)=>x===b[i]);
 const t=sub(sc(mul(H[0],H[2]),4n),mul(H[1],H[1])),a2=mul(H[0],H[0]),a3=mul(a2,H[0]);
 if(!eq(sc(mul(a2,H[3]),8n),mul(H[1],t))||!eq(sc(mul(a3,H[4]),64n),mul(t,t)))throw Error("non-square Kummer identity");
 const [u,v]=H[0],norm=u**3n+ea*u*v*v-eb*v**3n,r=sqrt(norm*B**3n);
 if(r*r!==norm*B**3n)throw Error("class norm");return{G:G.map(String),B:String(B),normSquare:true,quarticSquare:true};
}

const cases=[[-24,[-60,16,-72,512,-27]],[-43,[-24983,40592,-68628,-81184,48676]],[-29,[-3104,-3028,-17454,-3298,7372]],[38,[2533,4648,12264,-10352,-9692]],[54,[-7,64,144,400,-668]]];
const homogeneous=(F,s,t)=>F.reduce((a,c,i)=>a+BigInt(c)*s**BigInt(4-i)*t**BigInt(i),0n);
const residue=(x,m)=>Number((x%BigInt(m)+BigInt(m))%BigInt(m));
const report=[];
for(const [j,F] of cases){
 const {G,B,normSquare,quarticSquare}=verifyCovariants(8782,j,F);
 if(B!=='1')throw Error('unexpected abscissa denominator');
 if(j===-43){
  const f=F.map(x=>BigInt(x)/43n),g=G.map(x=>BigInt(x)/1849n);
  if(F.some((x,i)=>BigInt(x)!==43n*f[i])||G.some((x,i)=>BigInt(x)!==1849n*g[i]))throw Error('contents');
  const roots=[];for(let s=0;s<=43;s++){const a=BigInt(s===43?1:s),b=BigInt(s===43?0:1);
   if(residue(homogeneous(f,a,b),43)===0){const h=residue(homogeneous(g,a,b),43);if(!h)throw Error('common projective zero');roots.push([Number(a),Number(b),h]);}
  }
  report.push({j,F,G,B,normSquare,quarticSquare,prime:43,projectiveClasses:44,roots,commonRoots:0});
 }else{
  const scale=BigInt(j===-24?16:j===-29?1:4),k=6n*BigInt(j)/scale,g=G.map(x=>BigInt(x)/scale);
  if(G.some((x,i)=>BigInt(x)!==scale*g[i])||k*scale!==6n*BigInt(j))throw Error('normalization');
  const hits=Array(8).fill(0);let primitive=0;for(let s=0n;s<8n;s++)for(let t=0n;t<8n;t++){
   if((s%2n)===0n&&(t%2n)===0n)continue;primitive++;
   for(let z=1n;z<8n;z+=2n)hits[residue(homogeneous(g,s,t)+k*z*homogeneous(F,s,t),8)]++;
  }
  if(hits[0])throw Error('surviving primitive point');
  report.push({j,F,G,B,normSquare,quarticSquare,prime:2,scale:String(scale),k:String(k),primitive,oddZ:4,normalizedResidueCounts:hits});
 }
}
console.log(JSON.stringify(report,null,2));
