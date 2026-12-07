export function verifyCovariants(n,jj,FC){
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
