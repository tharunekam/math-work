function checkGroups(){
 let seed=712931,graphs=0,configurations=0,verifiedSquares=0,negative=0,zero=0;const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>5)%n;
 for(let g=0;g<320;g++){
  const n=3+rand(4),m=3+rand(4),p=Array.from({length:n+m},()=>1+rand(7)),t=1+rand(20),groups=[],G=Array(n+m);
  for(const [start,N]of [[0,n],[n,m]])for(let i=0;i<N;){let len=Math.min(N-i,1+rand(3)),group=[];for(let d=0;d<len;d++){let u=start+i+d;G[u]=groups.length;group.push(u);}groups.push(group);i+=len;}
  const bit=Array.from({length:n},()=>Array.from({length:m},()=>rand(2))),cost=(weights)=>{let D=0;for(let a=0;a<n;a++){let U=0;for(let b=0;b<m;b++)U+=(1-bit[a][b])*weights[n+b];D+=weights[a]*Math.max(0,t-U)**2;}for(let b=0;b<m;b++){let U=0;for(let a=0;a<n;a++)U+=bit[a][b]*weights[a];D+=weights[n+b]*Math.max(0,t-U)**2;}return D;};
  const faces=new Map(),cycles=[];for(let a=0;a<n;a++)for(let c=a+1;c<n;c++)for(let b=0;b<m;b++)if(!bit[a][b]&&bit[c][b])for(let d=0;d<m;d++)if(bit[a][d]&&!bit[c][d]){let fs=[[a,c,n+b],[a,c,n+d],[a,n+Math.min(b,d),n+Math.max(b,d)],[c,n+Math.min(b,d),n+Math.max(b,d)]],f=fs[rand(4)];faces.set(f.join(","),f);cycles.push([a,c,n+b,n+d,fs.map(x=>x.join(","))]);}
  let F=Array.from(faces.values());const costM=w=>F.reduce((s,[i,j,k])=>s+w[i]*w[j]*w[k],0);const orig=3*cost(p)+8*costM(p);let correction=0;
  for(const group of groups)for(let i=0;i<group.length;i++)for(let j=i+1;j<group.length;j++){const u=group[i],v=group[j];let W=0,X=0;
   if(u<n){for(let b=0;b<m;b++)if(bit[u][b]!==bit[v][b])W+=p[n+b];}
   else{for(let a=0;a<n;a++)if(bit[a][u-n]!==bit[a][v-n])W+=p[a];}
   for(const f of F)if(f.includes(u)&&f.includes(v))X+=p[f.find(q=>q!==u&&q!==v)];correction+=p[u]*p[v]*(3*W-8*X);}
  const now=Array(n+m).fill(0),mass=groups.map(gr=>gr.reduce((s,i)=>s+p[i],0));let den=1n;for(let s of mass)den*=BigInt(s);let expected=0n,total=0n;
  function visit(l,weight){if(l===groups.length){configurations++;for(const [a,c,b,d,fs]of cycles)if(now[a]&&now[c]&&now[b]&&now[d]){
    if(!fs.some(f=>faces.has(f)))throw Error("uncovered sampled square");verifiedSquares++;}
    expected+=weight*BigInt(3*cost(now)+8*costM(now));total+=weight;return;}
   for(let u of groups[l]){now[u]=mass[l];visit(l+1,weight*BigInt(p[u]));now[u]=0;}}
  visit(0,1n);if(total!==den||expected>den*BigInt(orig+correction))throw Error("representative inequality");graphs++;if(correction<0)negative++;if(expected===den*BigInt(orig+correction))zero++;
 }
 return {graphs,representative_outcomes:configurations,retained_squares_checked:verifiedSquares,negative_corrections:negative,sharp_expectation_bounds:zero,seed:712931};
}

console.log(JSON.stringify(checkGroups(), null, 2));
