function boundaryProfile(n,table,left,right){
 const pair=(a,b)=>b*(b-1)/2+a,bit=(m,a,b)=>Number(m>>BigInt(pair(a,b))&1n);
 const signs=Array.from({length:n},()=>Array.from({length:n},()=>Array(n)));let i=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)signs[a][b][c]=Number(table[i++]);
 if(i!==table.length)throw Error('wrong table size');
 const counts=Array.from({length:3},()=>[0,0]);let example=null;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
  const s=bit(left,a,b);if(bit(right,a,b)===s)counts[0][s]++;
  for(let c=b+1;c<n;c++)if(signs[a][b][c]===s){
   if(bit(right,b,c)===s)counts[1][s]++;
   for(let d=c+1;d<n;d++)if(signs[b][c][d]===s&&bit(right,c,d)===s){
    counts[2][s]++;if(s&&!example)example=[a,b,c,d];
   }
  }
 }
 const [four,five,six]=counts;
 const impossible=six[0]||six[1]||(four[0]&&four[1])||(five[0]&&five[1]);
 const choices=impossible?0n:five[0]||five[1]?1n:1n<<BigInt(n);
 return {counts,example,choices:String(choices)};
}
function reverseTable(n,table){
 const signs=new Map();let index=0,rev='';
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)signs.set([a,b,c].join(','),table[index++]);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)rev+=signs.get([n-1-c,n-1-b,n-1-a].join(','));
 return rev;
}
function unreverseMask(n,mask){
 let out=0n;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
  const u=n-1-b,v=n-1-a;if(mask>>BigInt(v*(v-1)/2+u)&1n)out|=1n<<BigInt(b*(b-1)/2+a);
 }return out;
}
function leastMark(n,table,topConstraints){
 const d=topConstraints(n,table);let forced=d.on,previous=-1n;
 while(forced!==previous){previous=forced;for(let k=0;k<d.m;k++)if(d.bits[k]&forced)forced|=d.R[k]}
 if(d.off&forced)throw Error('inconsistent one-sided extension');
 return forced;
}
function literalBad(n){
 const atom=new Map();let m=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)atom.set([a,b,c].join(','),1<<m++);
 const chains=new Map;
 for(let mask=0;mask<(1<<n);mask++){
  const v=[];for(let i=0;i<n;i++)if(mask>>i&1)v.push(i);if(v.length<2)continue;
  const key=[v[0],v.at(-1),v.length].join('/');let t=0;for(let i=0;i+2<v.length;i++)t|=atom.get(v.slice(i,i+3).join(','));
  if(!chains.has(key))chains.set(key,[]);chains.get(key).push(t);
 }
 const bad=new Uint8Array(1<<m),all=bad.length-1;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let h=2;h<=6;h++){
  const pos=chains.get([a,b,h].join('/'))||[],neg=chains.get([a,b,8-h].join('/'))||[];
  for(const x of pos)for(const y of neg){if(x&y)continue;const free=all&~(x|y);for(let t=free;;t=(t-1)&free){bad[t|x]=1;if(!t)break}}
 }
 return bad;
}
function testBoundaryAtSix(weakCount,extendAtTop){
 const bit=(a,b)=>b*(b-1)/2+a,map=[],bad=literalBad(6),project=new Uint16Array(bad.length),actual=new Uint8Array(1<<16);
 let k=0;for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++){
  if(a===0&&c===5)map.push(0);else if(a===0)map.push(1<<(4+bit(b-1,c-1)));else if(c===5)map.push(1<<(10+bit(a-1,b-1)));else map.push(1<<k++);
 }
 let total=0;for(let w=0;w<bad.length;w++){if(w)project[w]=project[w&(w-1)]|map[31-Math.clz32(w&-w)];if(!bad[w]){actual[project[w]]++;total++}}
 const distribution={};let viable=0;
 for(let t=0;t<16;t++){const s=Array.from({length:4},(_,i)=>String(t>>i&1)).join(''),rev=reverseTable(4,s);
  const left=[],right=[];for(let m=0;m<64;m++){
   left.push(!weakCount(5,extendAtTop(4,rev,unreverseMask(4,BigInt(m)))).some(Boolean));
   right.push(!weakCount(5,extendAtTop(4,s,BigInt(m))).some(Boolean));
  }
  for(let l=0;l<64;l++)for(let r=0;r<64;r++){
   let count=0;if(left[l]&&right[r]){viable++;count=Number(boundaryProfile(4,s,BigInt(l),BigInt(r)).choices);distribution[count]=(distribution[count]||0)+1}
   if(actual[t|(l<<4)|(r<<10)]!==count)throw Error('literal extension count mismatch');
  }
 }
 return {fullTables:bad.length,boundaries:actual.length,individuallyViable:viable,distribution,weakSixFree:total};
}
export {boundaryProfile,reverseTable,unreverseMask,leastMark,literalBad,testBoundaryAtSix};
