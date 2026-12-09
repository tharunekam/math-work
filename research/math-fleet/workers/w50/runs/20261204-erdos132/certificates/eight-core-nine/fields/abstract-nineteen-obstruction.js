'use strict';
const edits=[[3,12,9,2],[10,12,2,8],[4,13,9,6],[12,18,6,4],[8,18,9,2],[5,7,2,5],[0,9,9,6],[2,12,9,2],[9,18,9,2],[0,17,2,8],[7,15,8,1],[5,14,9,6],[4,10,6,4],[1,16,4,3],[7,17,9,2],[3,5,2,8],[6,17,8,1],[5,6,1,7]];
function cmRank(D){
 const p=1009,n=D.length,ind=new Map();for(let i=0;i<9;i++)for(let j=i;j<9;j++)for(let k=j;k<9;k++)ind.set([i,j,k].join(','),ind.size);
 const pivot=[],triples=[];
 const mod=a=>(a%p+p)%p,inv=a=>{let x=1,z=a;for(let e=p-2;e;e>>=1,z=z*z%p)if(e&1)x=x*z%p;return x;};
 const flat=(i,j,k)=>ind.get([i,j,k].sort((a,b)=>a-b).join(','));
 const permutations=[[0,1,2,1],[1,2,0,1],[2,0,1,1],[0,2,1,-1],[1,0,2,-1],[2,1,0,-1]];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
  const V=[b,c,d],G=V.map(x=>V.map(y=>(x===y?[[D[a][x],2]]:[[D[a][x],1],[D[a][y],1],[D[x][y],-1]])));
  const row=new Int32Array(ind.size);
  for(const [i,j,k,sgn] of permutations)for(let [u,l] of G[0][i])for(let [v,m] of G[1][j])for(let [w,h] of G[2][k])row[flat(u-1,v-1,w-1)]+=sgn*l*m*h;
  for(let q=0;q<ind.size;q++){const z=mod(row[q]);if(!z)continue;if(!pivot[q]){const I=inv(z);for(let h=q;h<ind.size;h++)row[h]=mod(row[h]*I);pivot[q]=row;triples.push([a,b,c,d]);break;}
  const r=pivot[q];for(let h=q;h<ind.size;h++)row[h]=mod(row[h]-z*r[h]);}
  if(triples.length===ind.size)return {p,rank:triples.length};
 }
 return {p,rank:triples.length};
}
const n=19,cyclic=(i,j)=>Math.min(Math.abs(i-j),19-Math.abs(i-j));
const D=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>cyclic(i,j)));
for(const [i,j,a,b] of edits){if(D[i][j]!==a)throw Error('edit precondition');D[i][j]=D[j][i]=b;}
const freq=Array(9).fill(0),masks=Array.from({length:9},()=>Array(19).fill(0));
for(let i=1;i<n;i++)for(let j=0;j<i;j++){const c=D[i][j]-1;freq[c]++;masks[c][i]|=1<<j;masks[c][j]|=1<<i;if(c===8&&cyclic(i,j)!==9)throw Error('diameter');}
for(let i=1;i<n;i++)for(let j=0;j<i;j++){
 let sum=0;for(let c=0;c<9;c++){const z=masks[c][i]&masks[c][j];if((z&(z-1))||((masks[c][i]&(1<<j))&&z))throw Error('short monochromatic cycle');if(z)sum++;}
 if(sum>2)throw Error('three common apices');
}
const target=[8,9,10,11,12,13],minimum={},ways={};
for(let mask=0;mask<1<<n;mask++){let v=mask,k=0;while(v){k++;v&=v-1;}if(!target.includes(k))continue;
 let palette=0;for(let i=1;i<n;i++)if(mask>>i&1)for(let j=0;j<i;j++)if(mask>>j&1)palette|=1<<(D[i][j]-1);
 let q=0;while(palette){q++;palette&=palette-1;}minimum[k]=Math.min(minimum[k]??9,q);ways[k]=(ways[k]??0)+1;
}
const gram=cmRank(D);
if(freq.join(',')!=='20,20,20,20,20,20,20,20,11'||minimum[8]!==7||minimum[13]!==9||gram.rank!==165)throw Error('unexpected spectrum');
console.log(JSON.stringify({freq,minimum,ways,gram}));
