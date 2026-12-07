// Enumerate pairwise-disjoint positive square inventories following a
// prescribed anchor, retaining a single square-area remainder. The index
// lists indices containing each label so incompatible choices are removed
// at once. Indices increase strictly to give each collection one ordering.
export function twoSquareTails(idx, anchor, anchorSide, maxN, maximumAdditional, limit=50000000) {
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
 const anchorCount=labels(a).length;
 function probe(total,covered,top) {
  const coveredCount=anchorCount+path.reduce((n,i)=>n+rows[i].ls.length,0);
  for(let n=Math.max(first,top,coveredCount+12);n<=Math.min(maxN,coveredCount+29);n++){
   const value=n*(n+1)*(n+2)/3-total;
   if(value<=0||value%4)continue;
   if(!squares.has(value)){
    const pairs=[];
    for(let u=2;2*u*u<=value;u+=2){const v=Math.sqrt(value-u*u);
      if(Number.isInteger(v)&&v%2===0)pairs.push([u,v]);}
    squares.set(value,pairs);
   }
   if(!squares.get(value).length)continue;
   const goal=((1n<<BigInt(n))-1n)^covered,remaining=labels(goal);
   for(const [u,v] of squares.get(value)){
    if(remaining.at(-1)>=v)continue;
    const key=goal.toString(16)+'/'+u;
    if(tail.has(key))continue;
    let area=1n;
    const desired=1n<<BigInt(u*u/2),cap=2n*desired-1n;
    for(const k of remaining)if(k<u)area=(area|(area<<BigInt(k*(k+1)/2)))&cap;
    if(!(area&desired))continue;
    tail.set(key,{N:n,newAnchor:anchor,others:path.map(i=>rows[i].mask.toString(16)),
      sides:[u,v],mask:goal.toString(16),labels:remaining.length});
   }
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

