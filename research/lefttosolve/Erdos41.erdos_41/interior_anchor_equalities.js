'use strict';
// Enumerate rows under inclusive cubic deadlines with a prescribed site at an interior rank.
function enumerate(seed,anchorRank,anchor,P,Q,target) {
  if(![P,Q,target,anchorRank].every(y=>Number.isSafeInteger(y)&&y>0)||
    !Number.isSafeInteger(anchor)||anchor<0||anchorRank>target||!Array.isArray(seed)||
    !seed.length||seed.some((x,i)=>!Number.isSafeInteger(x)||x<0||(i>0&&x<=seed[i-1]))||
    !Number.isSafeInteger(P*target**3))throw Error('expected a positive exact cutoff, ordered prefix and a valid anchor rank');
  const M=Math.floor(P*target**3/Q);
  if(!Number.isSafeInteger(4*M))throw Error('signed bit offsets exceed safe integer range');
  function add(old,x) {
    const ps=BigInt(x),qs=BigInt(M-x),next=Array(12);
    for(let p=0;p<=3;p++)for(let q=0;q<=2;q++) {
      const i=3*p+q;
      next[i]=old[i];
      if(p)next[i]|=next[i-3]<<ps;
      if(q)next[i]|=next[i-1]<<qs;
    }
    return next;
  }
  let l=Array(12).fill(0n);l[0]=1n;
  const init=[...seed,anchor];
  if(seed.length>=anchorRank||seed.at(-1)>=anchor||anchor*Q>P*anchorRank**3||
    seed.some((x,i)=>x*Q>P*(i+1)**3))throw Error('invalid seed or anchor');
  const sums=new Set();
  for(let i=0;i<init.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const y=init[i]+init[j]+init[k];if(sums.has(y))return {nodes:0,rows:[]};sums.add(y);
  }
  for(const x of init)l=add(l,x);
  const row=seed.slice(),rows=[];let nodes=0;
  function visit(s) {
    nodes++;
    if(row.length===target) {rows.push([...row]);return;}
    if(row.length===anchorRank-1) {row.push(anchor);visit(s);row.pop();return;}
    const lo=row.at(-1)+1;
    let hi=Math.floor(P*(row.length+1)**3/Q);
    if(row.length<anchorRank-1)hi=Math.min(hi,anchor-1);
    if(lo>hi)return;
    let mask=(~(s[11]>>BigInt(2*M+lo)))&((1n<<BigInt(hi-lo+1))-1n);
    for(let base=lo;mask!==0n;base+=32,mask>>=32n) {
      let word=Number(mask&0xffffffffn)>>>0;
      while(word!==0) {
        const bit=(word & -word)>>>0,x=base+31-Math.clz32(bit);
        if(!((s[10]>>BigInt(M+2*x))&1n)&&!((s[9]>>BigInt(3*x))&1n)) {
          row.push(x);visit(add(s,x));row.pop();
        }
        word=(word & (word-1))>>>0;
      }
    }
  }
  visit(l);return {nodes,rows};
}
if(typeof module!=='undefined'&&require.main===module){
  const [P,Q,target,rank,anchor]=process.argv.slice(2,7).map(Number);
  const seed=process.argv[7].split(',').map(Number);
  console.log(JSON.stringify(enumerate(seed,rank,anchor,P,Q,target)));
}
