function rareArmCases(){
 const mod=(x,p)=>(x%p+p)%p, N=a=>a[0]*a[0]-a[0]*a[1]+a[1]*a[1],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1]],gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
 function nextSplit(x){let p=Math.ceil(x);while(p%3!==1||!prime(p))p++;return p}
 function gen(p){for(let y=0;3*y*y<=4*p;y++){let d=4*p-3*y*y,h=Math.floor(Math.sqrt(d));if(h*h===d&&(y+h)%2===0)return[BigInt((y+h)/2),BigInt(y)]}throw Error("generator")}
 let cases=[],edges=0;
 for(let k of [2,3,4,6,8,10]){
  let n=k*k,ps=[];for(let m of [1,100,10000]){let p=nextSplit(12*n*m+1);ps.push(p,nextSplit(p+1))}
  let P=ps.reduce((a,p)=>a*BigInt(p),1n),alpha=ps.reduce((a,p)=>mul(a,gen(p)),[1n,0n]),beta=[alpha[0]-alpha[1],-alpha[1]];
  if(N(alpha)!==P||N(beta)!==P)throw Error("norm");
  let au=[],bu=[];for(let i=1;i<=2*k;i++)for(let j=1;j<=k;j++){if(i===2*k&&j===k)continue;(i<=k?bu:au).push([BigInt(i),BigInt(j)])}
  let A0=au.map(u=>mul(alpha,u)),B=bu.map(u=>mul(alpha,u)),A=A0.concat([beta]);
  if(A.length!==n||B.length!==n||new Set(A.concat(B).map(String)).size!==2*n)throw Error("disjoint");
  const major=new Set(),minor=new Set(),quotient=new Set(),palette=new Set(),div=ps.map(()=>0);
  let maxR=A.concat(B).reduce((a,b)=>N(b)>a?N(b):a,0n);
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    let a=A[i],b=B[j],dx=a[0]-b[0],dy=a[1]-b[1],L=dx*dx-dx*dy+dy*dy,alt=((2n*dx-dy)**2n+3n*dy*dy)/4n;
    if(L!==alt||L<=0n)throw Error("distance");
    palette.add(L);edges++;
    if(i<n-1){major.add(L);let u=au[i],v=bu[j],q=N([u[0]-v[0],u[1]-v[1]]);quotient.add(q);if(L!==P*q)throw Error("scaled")}
    else{minor.add(L);if(gcd(P,L)!==1n)throw Error("outlier");}
    for(let t=0;t<ps.length;t++)if(L%BigInt(ps[t])===0n)div[t]++;
  }
  if(major.size!==quotient.size||!major.has(P)||minor.size!==n||palette.size!==major.size+n||[...palette].reduce(gcd)!==1n||div.some(v=>v!==n*(n-1))||4n*maxR>=P*P)throw Error("assertion");
  cases.push({k,n,ps,P:String(P),alpha:alpha.map(String),beta:beta.map(String),A:A.map(z=>z.map(String)),B:B.map(z=>z.map(String)),majorK:major.size,outlierK:minor.size,K:palette.size,maxR2:String(maxR),dividing:div,primitive:true,palette:[...palette].sort((a,b)=>a<b?-1:a>b?1:0).map(String)})
 }
 return {classification:"RESEARCH_ONLY",cases,edges};
}
console.log(JSON.stringify(rareArmCases(),null,2));
