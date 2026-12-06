function scan(){
 const T=1536,S=8,W=T+2*S,N= (2*(T+S)-1)**2, P=new Uint8Array(200004); const primes=[];
 for(let p=2;p<P.length;p++)if(!P[p]){if(p%4===1)primes.push(p);for(let q=p*p;q<P.length;q+=p)P[q]=1;}
 const scopes=[[[5,97],[401,200003]],[[5,29],[137,200003]],[[5,997],[4001,200003]],[[5,97],[401,2003],[8009,200003]]], out=[];
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
 for(const blocks of scopes){
  const flags=new Uint8Array(N+1), need=(1<<blocks.length)-1;
  for(let k=0;k<blocks.length;k++)for(const p of primes)if(p>=blocks[k][0]&&p<=blocks[k][1])for(let v=p;v<=N;v+=p)flags[v]|=1<<k;
  const H=W+1, pre=new Uint32Array(H*H);
  for(let i=0;i<W;i++){let run=0;const x=2*(i-S)+1;for(let j=0;j<W;j++){const y=2*(j-S)+1;run+=flags[(x*x+y*y)/2]===need?1:0;pre[(i+1)*H+j+1]=pre[i*H+j+1]+run;}}
  const rows=Array.from({length:S-1},(_,i)=>({s:i+2,translations:0,best:null,nearest:null,largestFiber:0,arcBoundFailures:0,actualMixedPairs:0,fullPaletteChecks:0}));
  for(let a=0;a<=T;a++)for(let b=0;b<=a;b++)for(let s=2;s<=S;s++){
   const i=a+S-s,j=b+S-s,I=i+2*s,J=j+2*s;
   if(pre[I*H+J]-pre[i*H+J]-pre[I*H+j]+pre[i*H+j]!==4*s*s)break;
   const row=rows[s-2],hist={};let g=0,min=Infinity;
   for(let x=-2*s+1;x<=2*s-1;x+=2)for(let y=-2*s+1;y<=2*s-1;y+=2){const d=((2*a+x)**2+(2*b+y)**2)/2;hist[d]=(hist[d]||0)+1;g=gcd(g,d);min=Math.min(min,d);}
   if(g!==1)throw Error("nonprimitive");
   const K=Object.keys(hist).length, maxFiber=Math.max(...Object.values(hist)), L=2*s-1;
   // transformed patch radius L, determinant integer in transformed coordinates
   const dmin=blocks.reduce((z,B)=>z*primes.find(p=>p>=B[0]&&p<=B[1]),1);
   const arcSufficient=dmin*dmin*min>16*L**6;
   if(arcSufficient&&maxFiber>2**(blocks.length+1))row.arcBoundFailures++;
   const w={a,b,K,maxFiber,min,arcSufficient,hist};
   row.translations++;row.fullPaletteChecks+=4*s*s;row.actualMixedPairs+=(s*(s+1))**2;row.largestFiber=Math.max(row.largestFiber,maxFiber);
   if(!row.best||K<row.best.K||(K===row.best.K&&a*a+b*b<row.best.a**2+row.best.b**2))row.best=w;
   if(!row.nearest||a*a+b*b<row.nearest.a**2+row.nearest.b**2)row.nearest=w;
  }
  out.push({blocks,rows});
 }
 return {T,S,translationScopes:(T+1)*(T+2)/2,primeCount:primes.length,out};
}
console.log(JSON.stringify(scan(),null,2));
