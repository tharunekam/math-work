function warmupAudit(maxWidth=8,maxLength=8) {
 const rows=[];let clocks=0,total=0,individual=0;
 for(let k=1;k<=maxWidth;k++){
  const n=2**k,flags=Array.from({length:n},(_,i)=>1n<<BigInt(i)),full=(1n<<BigInt(n))-1n,ev=full/3n,lookup=[new Map(),new Map()];
  const succ=[0,1].map(b=>flags.map((_,x)=>flags[(((x<<1)|b)^(x|(x>>1)))&(n-1)]|flags[(((x<<1)|b)^(x|(x>>1)|(1<<(k-1))))&(n-1)]));
  function step(A,b){const cache=lookup[b];if(!cache.has(A)){let im=0n;for(let i=0;i<n;i++)if(A&flags[i])im|=succ[b][i];cache.set(A,im)}return cache.get(A)}
  let max=0,arg="",yes=0,byDepth={};
  for(let len=0;len<=maxLength;len++)for(let code=0;code<2**len;code++){
   const word=Array.from({length:len},(_,i)=>(code>>i)&1);let A=full,ever=false,depth=0;
   while(true){
    let B=A,forced=true;
    for(const letter of word){if(!letter&&(B&ev)&&(B&(full^ev)))forced=false;B=step(B,letter)}
    total++;individual+=len;
    if(B===0n||(B&A)!==B)throw Error("nonempty descent failure");
    if(ever&&!forced)throw Error("tail monotonicity failure");
    ever||=forced;
    if(B===A){if(depth>n-1||forced!==ever)throw Error("warmup bound failure");if(forced)yes++;break}
    A=B;depth++;
   }
   byDepth[depth]=(byDepth[depth]||0)+1;clocks++;if(depth>max){max=depth;arg=word.join("")};
  }
  rows.push({width:k,state_bound:n,max_first_stable_period:max,example:arg,accepted_after_saturation:yes,by_depth:byDepth});
 }
 return {empty_included:true,max_length:maxLength,words_by_width:2**(maxLength+1)-1,widths_checked:maxWidth,width_word_cases:clocks,complete_period_updates:total,individual_strip_set_updates:individual,rows};
}

console.log(JSON.stringify(warmupAudit(),null,2));
