function experiment(){
 const scopes=[[5,101,109,13],[5,41,101,13],[5,257,269,17],[13,1009,1013,17],[41,257,269,53],[5,13,17,29]],sizes=[8,16,32,64,128];
 const norm=z=>z[0]*z[0]+z[1]*z[1],mul=(z,w)=>[z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]], key=z=>z.join(","), gcd=(x,y)=>y?gcd(y,x%y):x;
 function factor(p){for(let x=1;x*x<=p;x++)for(let y=0;x*x+y*y<=p;y++)if(x*x+y*y===p)return [x,y];throw Error("no factor")}
 function mask(g,m,par,used,reverse){
   let arr=[],R=Math.floor(Math.sqrt(4*m))+3;
   for(let y=-R;y<=R;y++)for(let x=-R;x<=R;x++)if(((x+y)%2+2)%2===par){let z=mul(g,[x,y]);if(!used.has(key(z)))arr.push(z);}
   arr.sort((a,b)=>norm(a)-norm(b)+(0)|| (reverse?b[0]-a[0]:a[0]-b[0])||a[1]-b[1]);
   arr=arr.slice(0,m);if(arr.length!==m||norm(arr[m-1])>=norm(g)*(R+1)**2)throw Error("incomplete");
   for(const z of arr)used.add(key(z));return arr;
 }
 function count(primes,n,s,rev){
   let f=primes.map((p,i)=>{let z=factor(p);return [z[0],z[1]*s[i]]});
   let g=[mul(f[0],f[1]),mul(f[2],f[3]),mul(f[0],f[2]),mul(f[1],f[3])];
   let A=[],B=[];for(let k=0;k<2;k++){let u=new Set(),out=k?B:A;for(let i=0;i<2;i++)out.push(mask(g[2*k+i],n/2,k,u,rev));}
   if(new Set([...A.flat(),...B.flat()].map(key)).size!==2*n)throw Error("overlap");
   let S=new Set(),blocks=[];
   for(let i=0;i<2;i++)for(let j=0;j<2;j++){
     let V=new Set(),P=new Set(),p=primes[2*i+j],q=f[2*i+j];
     for(const a of A[i])for(const b of B[j]){
       let z=[a[0]-b[0],a[1]-b[1]],t=norm(z),w=mul(z,[q[0],-q[1]]);
       if(!Number.isSafeInteger(t)||!t||t%p||w.some(v=>v%p))throw Error("divisor");
       V.add(key(z));P.add(t);S.add(t);
     }
     blocks.push({pairs:n*n/4,vectors:V.size,palette:P.size,max_norm:Math.max(...P)});
   }
   let spectrum=Array.from(S).sort((a,b)=>a-b);
   return {count:S.size,gcd:spectrum.reduce(gcd),max_norm:spectrum.at(-1),blocks,signs:s,reverse:rev,generators:g,A,B,spectrum};
 }
 let out=[];
 for(const primes of scopes)for(const n of sizes){
   let cases=[];
   for(let mask=0;mask<8;mask++)for(const rev of [false,true]){
     let s=[1,...[2,1,0].map(k=>(mask>>k)&1?-1:1)];cases.push(count(primes,n,s,rev));
   }
   let best=cases.reduce((a,b)=>a.count<=b.count?a:b);out.push({primes,n,cases:cases.length,min:best.count,max:Math.max(...cases.map(z=>z.count)),all_counts:cases.map(z=>z.count),best});
 }
 return out;
}
console.log(JSON.stringify(experiment()));
