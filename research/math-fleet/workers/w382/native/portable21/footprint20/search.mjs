/** Exact existence of a free right-half word of a given size, subject only to a
permitted central 22-bit footprint. For a minimal viable footprint, every set
bit must be selected; all smaller footprints have already been excluded. */
export function rightFootprint(goal){
  if(goal!==19&&goal!==20)throw Error('supported target is 19 or 20');
  const count=x=>{x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);
    return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
  const legal=(w,n)=>{for(let d=1;3*d<n;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d)))return false;return true;};
  const crosses=[[],[],[],[]];
  for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
    let l=0,r=0;
    for(let j=0;j<4;j++){const i=a+j*d;if(i<22)l|=1<<i;else r|=1<<(i-22);}
    if(l&&r)crosses[count(l)].push([l,r]);
  }
  const tails=Array.from({length:24},()=>[]),sizes=Array(24).fill(0);
  for(let w=0;w<2**23;w++)if(legal(w,23)){
    const k=count(w);sizes[k]++;if(k>=goal-13&&k<=14)tails[k].push(w);
  }
  const incompatible=tails.map(rows=>Uint32Array.from(rows,w=>{
    let mask=0;for(const [l,r] of crosses[1])if((w&r)===r)mask|=l;return mask;
  }));
  const state=new Int8Array(1<<22),minimal=[];
  let subproblems=0,exactTests=0,tailVisits=0;
  function exists(A){
    if(state[A])return state[A]===1;
    subproblems++;const k=count(A);
    if(k<goal-14){state[A]=-1;return false;}
    for(let q=A;q;q&=q-1){if(exists(A^(q&-q))){state[A]=1;return true;}}
    if(!legal(A,22)){state[A]=-1;return false;}
    if(k>13)throw Error('a free central footprint exceeded its 13-site bound');
    let forbidden=0;const pairs=[];
    for(const [l,r] of crosses[3])if((A&l)===l)forbidden|=r;
    for(const [l,r] of crosses[2])if((A&l)===l)pairs.push(r);
    exactTests++;const list=tails[goal-k],back=incompatible[goal-k];
    for(let i=0;i<list.length;i++){
      tailVisits++;const B=list[i];
      if((B&forbidden)||(back[i]&A)||pairs.some(r=>(B&r)===r))continue;
      const word=A+B*2**22;
      minimal.push([A,word]);state[A]=1;return true;
    }
    state[A]=-1;return false;
  }
  return {exists,minimal,sizes,summary:()=>({subproblems,exactTests,tailVisits,minimal: minimal.length})};
}