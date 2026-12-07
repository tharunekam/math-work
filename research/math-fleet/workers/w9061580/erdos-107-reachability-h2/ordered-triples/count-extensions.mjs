import assert from 'node:assert/strict';
function countExtensions(n,table,includePacketEdges) {
 const pairs=[],number=new Map(),T=new Map(),pkey=(a,b)=>a*n+b,key=(a,b,c)=>(a*n+b)*n+c;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){number.set(pkey(a,b),pairs.length);pairs.push([a,b]);}
 let ii=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)T.set(key(a,b,c),table[ii++]==='1');
 if(ii!==table.length)throw Error('Invalid table');
 const bit=i=>1n<<BigInt(i),R=pairs.map((_,i)=>bit(i)),P=Array.from({length:7},()=>[[],[]]),m=pairs.length;
 const id=(a,b)=>number.get(pkey(a,b)),O=(a,b,c)=>T.get(key(a,b,c));
 function extend(t,s){const k=t.length;P[k][+s].push([t[0],id(t[k-2],t[k-1])]);if(k===5)return;for(let v=t.at(-1)+1;v<n;v++)if(O(t[k-2],t[k-1],v)===s)extend([...t,v],s);}
 for(const [a,b] of pairs){extend([a,b],false);extend([a,b],true);}
 if(includePacketEdges)for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
   let [x,y,z]=[id(b,c),id(a,c),id(a,b)];if(!O(a,b,c))[x,z]=[z,x];R[x]|=bit(y);R[y]|=bit(z);
 }
 for(const [p,q] of [[3,3],[2,4]])for(const [a,x] of P[p][1])for(const [b,y] of P[q][0])if(a===b)R[x]|=bit(y);
 for(let k=0;k<m;k++)for(let i=0;i<m;i++)if(R[i]&bit(k))R[i]|=R[k];
 const B=Array(m).fill(0n);for(let i=0;i<m;i++)for(let j=0;j<m;j++)if(R[i]&bit(j))B[j]|=bit(i);
 let yes=0n,no=0n;for(const [,s] of P[5][0])yes|=R[s];for(const [,g] of P[4][1])no|=B[g];
 const universe=(1n<<BigInt(m))-1n,free=universe&~(yes|no);
 const pop=x=>x.toString(2).replaceAll('0','').length;
 if(yes&no)return {count:'0'};
 let nodes=0;const memo=new Map(),ones=Array.from({length:m},(_,i)=>bit(i));
 function ways(left){
  if(!left)return 1n;if(memo.has(left))return memo.get(left);nodes++;
  let singleton=0n,pivot=-1,score=-1;
  for(let i=0;i<m;i++)if(left&ones[i]){
   const above=R[i]&left,below=B[i]&left;
   if((above|below)===ones[i]){singleton|=ones[i];continue;}
   const a=pop(above),b=pop(below),v=a*b;if(v>score){score=v;pivot=i;}
  }
  let ans;if(singleton)ans=(1n<<BigInt(pop(singleton)))*ways(left&~singleton);
  else ans=ways(left&~R[pivot])+ways(left&~B[pivot]);memo.set(left,ans);return ans;
 }
 return {count:ways(free).toString(),forcedYes:pop(yes),forcedNo:pop(no),free:pop(free),nodes};
}
function weightedExtensions(n,table,includePacketEdges) {
 const pairs=[],number=new Map(),T=new Map(),pkey=(a,b)=>a*n+b,key=(a,b,c)=>(a*n+b)*n+c;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){number.set(pkey(a,b),pairs.length);pairs.push([a,b]);}
 let ii=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)T.set(key(a,b,c),table[ii++]==='1');
 if(ii!==table.length)throw Error('Invalid table');
 const bit=i=>1n<<BigInt(i),R=pairs.map((_,i)=>bit(i)),P=Array.from({length:7},()=>[[],[]]),m=pairs.length;
 const id=(a,b)=>number.get(pkey(a,b)),O=(a,b,c)=>T.get(key(a,b,c));
 function extend(t,s){const k=t.length;P[k][+s].push([t[0],id(t[k-2],t[k-1])]);if(k===5)return;for(let v=t.at(-1)+1;v<n;v++)if(O(t[k-2],t[k-1],v)===s)extend([...t,v],s);}
 for(const [a,b] of pairs){extend([a,b],false);extend([a,b],true);}
 if(includePacketEdges)for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
   let [x,y,z]=[id(b,c),id(a,c),id(a,b)];if(!O(a,b,c))[x,z]=[z,x];R[x]|=bit(y);R[y]|=bit(z);
 }
 for(const [p,q] of [[3,3],[2,4]])for(const [a,x] of P[p][1])for(const [b,y] of P[q][0])if(a===b)R[x]|=bit(y);
 for(let k=0;k<m;k++)for(let i=0;i<m;i++)if(R[i]&bit(k))R[i]|=R[k];
 const B=Array(m).fill(0n);for(let i=0;i<m;i++)for(let j=0;j<m;j++)if(R[i]&bit(j))B[j]|=bit(i);
 let yes=0n,no=0n;for(const [,s] of P[5][0])yes|=R[s];for(const [,g] of P[4][1])no|=B[g];
 const universe=(1n<<BigInt(m))-1n,free=universe&~(yes|no);
 const pop=x=>x.toString(2).replaceAll('0','').length;
 if(yes&no)return {count:'0'};
 const digit=1n<<BigInt(m+1);
 const memo=new Map;
 function poly(left){
  if(left===0n)return 1n;if(memo.has(left))return memo.get(left);
  let idx=-1,best=-1;
  for(let i=m-1;i>=0;i--)if(left&bit(i)){const rank=pop((R[i]|B[i])&left);if(rank>best){best=rank;idx=i;}}
  let v;if(best===1)v=(1n+digit)**BigInt(pop(left));
  else {const above=left&R[idx];v=poly(left&~B[idx])+digit**BigInt(pop(above))*poly(left&~above);}
  memo.set(left,v);return v;
 }
 let packed=poly(free)*digit**BigInt(pop(yes));const coeff=[];
 while(packed){coeff.push((packed%digit).toString());packed/=digit;}
 return {coeff,count:coeff.reduce((a,b)=>a+BigInt(b),0n).toString(),min:coeff.findIndex(v=>v!=='0'),max:coeff.length-1};
}
const t='0011000000100111110111111111011111000000100000000000000110000110011111111111100111110111111111011111000000100000000001001111011110011111111111101111101111100000010000000000000010000011001111111111110000000000000000000000010000011001111111111110000000000101111101111001111111111110010111110111101111111111111111111100111111111111000111111111111011111110000000000000';
const expected=[{"coeff":["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1","2","4","5","7","9","11","12","12","11","11","12","13","13","13","13","12","12","13","16","17","17","16","13","10","7","5","3","3","3","4","3","4","5","7","10","14","19","24","29","32","33","34","34","33","31","29","25","22","18","14","10","7","4","2","1"],"count":"744","min":16,"max":71},{"coeff":["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0","1","19","171","969","3889","11914","30226","72319","189969","559390","1641718","4354862","10054073","20050519","34614785","51952387","68085721","78276297","79459068","72053320","59685574","46929753","36767224","29575885","24030675","18774109","13438558","8531281","4721180","2320408","1341845","2119905","6540634","20216014","55722655","135585813","291298074","553554340","932441160","1395244400","1858010495","2205043005","2334086920","2204138530","1856020650","1391988290","927986060","548354340","286097785","131128141","52451256","18156204","5379616","1344904","278256","46376","5984","561","34","1"],"count":"17880768512","min":15,"max":74}];
for(const [i,packet] of [true,false].entries()){
 const c=countExtensions(14,t,packet),p=weightedExtensions(14,t,packet);
 assert.deepEqual(p,expected[i]);assert.equal(c.count,p.count);
 console.log({packet,...c,min:p.min,max:p.max});
}
