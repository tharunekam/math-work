function admitOrderedPalette(path,n,bank,Q){
 const kmax=n-1,tail=Array.from({length:n},()=>Array.from({length:n},()=>new Uint8Array(5)));
 const edge=Array.from({length:n},(_,i)=>Array.from({length:n},(_,k)=>bank[path[i]][path[(i+k)%n]]));
 for(let i=0;i<n;i++)for(let k=n-2;k>=0;k--){tail[i][k].set(tail[i][k+1]);tail[i][k][edge[i][k+1]]++;}
 const memo=new Set(),left=[...Q];
 function search(frontier){
  if(frontier.every(v=>v===kmax))return [];
  const key=frontier.join(",")+"/"+left.join(",");
  if(memo.has(key))return null;memo.add(key);
  for(let i=0;i<n;i++)for(let h=1;h<5;h++)if(tail[i][frontier[i]][h]>left[h])return null;
  for(let h=1;h<=4;h++)if(left[h]){
   let changed=false;
   const next=frontier.map((k,i)=>{
    if(k<kmax && edge[i][k+1]===h && frontier[(i+1)%n]>=k){changed=true;return k+1;}return k;
   });
   if(!changed)continue;
   left[h]--;const suffix=search(next);left[h]++;
   if(suffix)return [h,...suffix];
  }
  return null;
 }
 return search(Array(n).fill(0));
}
// Cyclic endpoint order constraints for matched diameter segments.
function checkOrder(mask,code) {
 const T=[];for(let a=0;a<25;a++)if(mask&(1<<a))T.push(a);
 const n=T.length,Q=[0,...[9,6,3,0].map(j=>(code>>j)&7)];
 const bank=T.map(a=>T.map(b=>((a%5-b%5)**2+2*((a/5|0)-(b/5|0))**2)%5));
 const N=T.map((_,a)=>[0,1,2,3,4].map(h=>bank[a].reduce((s,c,i)=>s+(c===h?(1<<i):0),0)));
 const count=new Uint8Array(1<<n);
 for(let m=1;m<count.length;m++)count[m]=1+count[m&(m-1)];
 const degree=N.map(v=>v.map(m=>count[m]));
 const path=new Uint8Array(2*n),chain=new Uint8Array(4*n*n*5);
 const index=(a,b)=>(a*2*n+b)*5;
 const visits=Array(n+1).fill(0);let fullOrders=0,paletteWord=null;
 function allowed(j) {
  const b=path[j];let interval=1<<b;
  for(let i=j-1;i>=Math.max(0,j+1-n);i--){
   const a=path[i],color=bank[a][b],at=index(i,j),left=index(i,j-1),right=index(i+1,j);
   interval|=1<<a;
   for(let h=1;h<=4;h++){
    const length=Math.max(chain[left+h],chain[right+h])+(h===color);
    chain[at+h]=length;
    const outside=Math.max(degree[a][h]-count[N[a][h]&interval],degree[b][h]-count[N[b][h]&interval]);
    if(length+outside>Q[h])return false;
   }
  }
  return true;
 }
 function go(depth,remaining){
  visits[depth]++;
  if(!remaining){
   for(let k=0;k<n-1;k++){path[k+n]=path[k];if(!allowed(k+n))return null;}
   fullOrders++;const word=admitOrderedPalette(path,n,bank,Q);if(!word)return null;paletteWord=word;
   return [...path.slice(0,n)].map(i=>T[i]);
  }
  for(let m=remaining;m;m&=m-1){
   const bit=m&-m,a=31-Math.clz32(bit);
   if(depth===n-1 && a<path[1])continue;
   path[depth]=a;
   if(allowed(depth)){const result=go(depth+1,remaining^bit);if(result)return result;}
  }
  return null;
 }
 const roots=Array.from({length:n},(_,i)=>i).sort((a,b)=>
  [1,2,3,4].filter(h=>degree[b][h]===Q[h]).length-[1,2,3,4].filter(h=>degree[a][h]===Q[h]).length);
 path[0]=roots[0];
 const witness=go(1,((1<<n)-1)^(1<<roots[0]));
 return {mask,quota:Q.slice(1),witness,paletteWord,fullOrders,visits};
}

export {checkOrder};
