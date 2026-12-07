function makeMarked172(){
 const n=12,T=[],growth=[],idx=new Map,pc=new Uint8Array(8192);for(let m=1;m<8192;m++)pc[m]=pc[m&(m-1)]+1;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){idx.set(1<<a|1<<b|1<<c,T.length);T.push([a,b,c]);}
 for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++)growth.push(c===12?[a,b]:idx.get(1<<a|1<<b|1<<c));
 return function run(word,flags,emit){
 const g=Array.from({length:n},()=>new Uint16Array(n)),deg=new Uint8Array(n);let e=0;for(let j=0;j<T.length;j++)if(word[j]==='1'){e++;const[a,b,c]=T[j];deg[a]++;deg[b]++;deg[c]++;
 g[a][b]|=1<<c;g[b][a]|=1<<c;g[a][c]|=1<<b;g[c][a]|=1<<b;g[b][c]|=1<<a;g[c][b]|=1<<a;}
 const count={flags:0,nodes:0,rows:0},required=172-e;
 for(const [z,O,inside]of flags){count.flags++;const lo=new Uint8Array(n),pair=Array.from({length:n},()=>new Int8Array(n)),start=new Uint16Array(n);
  for(let i=0;i<n;i++){lo[i]=Math.max(0,172-Math.min(e,i===z?132:(O>>i&1)?135:133)-deg[i]);start[i]=4095^(1<<i);
   if(inside&&i===z)start[i]&=~O;if(inside&&(O>>i&1))start[i]&=~(1<<z);
   for(let j=0;j<i;j++){const rem=(O>>i&1)+(O>>j&1),bound=i===z||j===z?102:rem===0?99:rem===1?101:102;
    pair[j][i]=172-bound-deg[i]-deg[j]+pc[g[i][j]];}
  }
  const binom=Array.from({length:13},()=>new Uint16Array(13));for(let i=0;i<13;i++){binom[i][0]=binom[i][i]=1;for(let j=1;j<i;j++)binom[i][j]=binom[i-1][j-1]+binom[i-1][j];}
  function solve(V,used,A,Y){count.nodes++;const left=required-used;if(!V){if(left===0){const raw=growth.map(i=>typeof i==='number'?word[i]:String(Y[i[0]]>>i[1]&1)).join('');count.rows++;emit([raw,z,O|(inside?4096:0),1].join(' '));}return;}
    const cur=new Uint8Array(n),ub=new Uint8Array(n),lb=lo.slice(),avail=new Uint16Array(n);
    for(let i=0;i<n;i++){cur[i]=pc[Y[i]];avail[i]=A[i]&V;ub[i]=cur[i]+((V>>i&1)?pc[avail[i]]:0);}
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const sel=Y[i]>>j&1,x=sel||((V>>i&1)&&(avail[i]>>j&1));
     if(ub[i]+ub[j]-x<pair[i][j])return;lb[i]=Math.max(lb[i],pair[i][j]+sel-ub[j]);lb[j]=Math.max(lb[j],pair[i][j]+sel-ub[i]);}
    let min=0,max=0;for(let m=V;m;m&=m-1){const i=31-Math.clz32(m&-m),l=Math.max(0,lb[i]-cur[i]),a=pc[avail[i]];if(l>a)return;min+=l;max+=a;}
    if(2*left<min||2*left>max)return;let budget=max/2-left;
    if(budget<pc[V]*(pc[V]-1)/6){const w=avail.slice();for(let i=0;i<n;i++)if(V>>i&1)for(let m=w[i]&~((2<<i)-1);m;m&=m-1){const j=31-Math.clz32(m&-m);if(!(w[i]>>j&1))continue;const b=w[i]&w[j]&g[i][j]&~((2<<j)-1);if(b){const k=31-Math.clz32(b&-b);if(--budget<0)return;w[i]&=~(1<<j|1<<k);w[j]&=~(1<<i|1<<k);w[k]&=~(1<<i|1<<j);}}}
    let best=-1,lc=0,hc=0,width=1e7;for(let m=V;m;m&=m-1){const i=31-Math.clz32(m&-m),own=Math.max(0,lb[i]-cur[i]),av=pc[avail[i]],l=Math.max(own,left-max/2+av),h=Math.min(av,left,2*left-min+own);if(l>h)return;
     let ways=0;for(let j=l;j<=h;j++)ways+=binom[av][j];if(ways<width){width=ways;best=i;lc=l;hc=h;}}
    const rem=V^(1<<best),item=A[best]&rem;for(let N=item;;N=(N-1)&item){const k=pc[N];if(k>=lc&&k<=hc){const B=A.slice(),Z=Y.slice();for(let m=N;m;m&=m-1){const i=31-Math.clz32(m&-m);Z[i]|=1<<best;Z[best]|=1<<i;B[i]&=~(g[best][i]&N);}solve(rem,used+k,B,Z);}if(!N)break;}
  }solve(4095,0,start,new Uint16Array(n));
 }return count;
 };}

module.exports={makeMarked172};
