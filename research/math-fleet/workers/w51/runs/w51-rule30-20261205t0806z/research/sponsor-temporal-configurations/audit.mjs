function graph(T,p) {
 const n=T+p,N=3**n,F=new Int32Array(N),degree=new Int32Array(N),stack=new Int32Array(N);
 const digits=new Uint8Array(n);
 for(let i=0;i<N;i++) {
   let u=i;
   for(let j=0;j<n;j++){digits[j]=u%3;u=Math.floor(u/3)}
   let v=0;
   for(let j=n-1;j>=0;j--){
      const b=digits[j]===2,next=digits[j+1===n?T:j+1]===2,west=next!==(digits[j]!==0);
      v=3*v+(west?2:b?1:0);
   }
   F[i]=v;degree[v]++;
 }
 let top=0,pruned=0;
 for(let i=0;i<N;i++)if(!degree[i])stack[top++]=i;
 while(top){const i=stack[--top];pruned++;const v=F[i];if(--degree[v]===0)stack[top++]=v}
 let cycles=0,rows=0;const lengths={},mismatch=[];
 for(let i=0;i<N;i++)if(degree[i]){
   let v=i,path=[];
   do {degree[v]=0;path.push(v);v=F[v]}while(v!==i);
   const len=path.length;lengths[len]=(lengths[len]||0)+1;cycles++;rows+=len;
   // Recorded states move west. The Rule 30 left input is the next cycle vertex.
   let current=path.map(z=>Number(z%3===2)),initial=current.slice(),after=null;
   for(let t=0;t<=n;t++) {
     if(t===T)after=current.slice();
     if(t===n){if(current.some((b,j)=>b!==after[j]))throw Error('Wrong temporal return');break}
     for(let j=0;j<len;j++) {
       const digit=Math.floor(path[j]/3**t)%3;
       const expected=current[j]?2:current[(j+len-1)%len];
       if(digit!==expected)throw Error('physical label mismatch');
     }
     current=current.map((b,j)=>current[(j+1)%len]^(b|current[(j+len-1)%len]));
   }
   if(new Set(path).size!==len)throw Error('Repeated cycle');
 }
 if(rows!==N-pruned)throw Error('Wrong pruning');
 return {T,p,ternary_states:N,returning_rows:rows,spatial_orbits:cycles,least_spatial_periods:lengths};
}
function binaryPairGraph(T,p) {
 const n=T+p,width=1<<n,mask=width-1,N=width*width;
 const degrees=new Uint32Array(N),queue=new Uint32Array(N);
 function step(s){
   const east=s>>>n,center=s&mask;
   const next=(center>>>1)|(((center>>>T)&1)<<(n-1));
   return (center<<n)|(next^(center|east));
 }
 for(let s=0;s<N;s++)degrees[step(s)]++;
 let top=0;
 for(let s=0;s<N;s++) if(!degrees[s])queue[top++]=s;
 while(top){const s=queue[--top], v=step(s); if(--degrees[v]===0)queue[top++]=v}
 const histogram={};let rows=0,orbits=0;
 for(let s=0;s<N;s++)if(degrees[s]){
   let v=s,k=0;do{degrees[v]=0;v=step(v);k++}while(v!==s);
   histogram[k]=(histogram[k]||0)+1;rows+=k;orbits++;
 }
 return {T,p,binary_pair_states:N,returning_rows:rows,spatial_orbits:orbits,least_spatial_periods:histogram};
}
const cases=[];for(let n=1;n<=11;n++)for(let T=0;T<n;T++){const a=graph(T,n-T),b=binaryPairGraph(T,n-T);if(a.returning_rows!==b.returning_rows||JSON.stringify(a.least_spatial_periods)!==JSON.stringify(b.least_spatial_periods))throw Error("Independent map mismatch");cases.push({...a,binary_pair_states:b.binary_pair_states});}
console.log(JSON.stringify({method:"independent whole-graph peeling followed by direct physical evolution",ternary_states:cases.reduce((a,b)=>a+b.ternary_states,0),binary_pair_states:cases.reduce((a,b)=>a+b.binary_pair_states,0),rows_verified:cases.reduce((a,b)=>a+b.returning_rows,0),cases},null,2));
