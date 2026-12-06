// Enumerate pairwise-disjoint positive square inventories following a
// prescribed anchor, retaining a single square-area remainder. The index
// lists indices containing each label so incompatible choices are removed
// at once. Indices increase strictly to give each collection one ordering.
export function singleSquareTails(idx, anchor, anchorSide, maxN, maximumAdditional, limit=50000000) {
 const a=BigInt("0x"+anchor), first=a.toString(2).length;
 const avoid=[0,32,64].map(k=>Number(a>>BigInt(k)&4294967295n));
 const rows=[], squares=new Map();
 function labels(m){const ls=[];for(let k=1;m;m>>=1n,k++)if(m&1n)ls.push(k);return ls;}
 for(let i=0;i<idx.nrows;i++){
  if(idx.words[0][i]&avoid[0]||idx.words[1][i]&avoid[1]||idx.words[2][i]&avoid[2])continue;
  const mask=idx.value(i), ls=labels(mask);
  rows.push({mask,ls,top:ls.at(-1),area:ls.reduce((n,k)=>n+k*(k+1),0)});
 }
 const size=Math.ceil(rows.length/32), incompatible=Array.from({length:maxN+1},()=>new Uint32Array(size));
 rows.forEach((r,i)=>{for(const k of r.ls)incompatible[k][i>>>5]|=1<<(i%32);});
 const initial=new Uint32Array(size).fill(4294967295);
 if(rows.length%32)initial[size-1]=2**(rows.length%32)-1;
 const stack=[],path=[],byDepth=Array(maximumAdditional+1).fill(0);
 for(let d=0;d<=maximumAdditional;d++)stack.push(new Uint32Array(size));
 const tail=new Map();let branches=0,limited=false;
 function probe(total,covered,top) {
  if(!squares.has(total)){
   const choices=[];
   for(let n=first;n<=maxN;n++){const value=n*(n+1)*(n+2)/3-total;
    const s=Math.sqrt(value);if(Number.isInteger(s)&&s>0&&!(s%2))choices.push([n,s]);}
   squares.set(total,choices);
  }
  for(const [n,s] of squares.get(total)){
   if(n<top)continue;const rest=((1n<<BigInt(n))-1n)^covered;
   if(!rest||rest.toString(2).length>=s)continue;
   const key=rest.toString(16);if(tail.has(key))continue;
   tail.set(key,{N:n,newAnchor:anchor,others:path.map(i=>rows[i].mask.toString(16)),targetSide:s,mask:key,labels:labels(rest).length});
  }
 }
 function select(depth,lo,candidates,area,covered,top){
  for(let j=lo;j<size;j++)for(let v=candidates[j];v;v=(v^(v&-v))>>>0){
   if(++branches>limit){limited=true;return;}
   const i=32*j+31-Math.clz32(v&-v),r=rows[i],total=area+r.area,m=covered|r.mask,n=Math.max(top,r.top);
   path.push(i);byDepth[depth]++;
   if(depth===maximumAdditional)probe(total,m,n);
   else{
    const next=stack[depth];
    for(let h=j;h<size;h++)next[h]=candidates[h];
    next[j]&=~(2**((i%32)+1)-1);
    for(const k of r.ls)for(let h=j;h<size;h++)next[h]&=~incompatible[k][h];
    select(depth+1,j,next,total,m,n);
   }
   path.pop();if(limited)return;
  }
 }
 if(rows.length)select(1,0,initial,anchorSide**2,a,first);
 return {anchor,anchorSide,rows:rows.length,maximumAdditional,branches,limited,byDepth,tail:[...tail.values()]};
}
