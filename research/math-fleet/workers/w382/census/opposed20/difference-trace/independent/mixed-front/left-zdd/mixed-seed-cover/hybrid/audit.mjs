// Replay hybrid cuts by intersecting the actual non-bank, unary-positive
// physical leaves. No segment summary or inherited witness is used.
export function auditHybrid(tree,bankWords,up,checker,raw,receipt){
  const {low,high,counts,level}=tree,root=low.length-1,lo=receipt.lo,hi=receipt.hi,bank=new Set(bankWords);
  const words=new Float64Array(hi-lo),hard=new Uint8Array(hi-lo),triples=[];
  for(let d=1;d<=22;d++)for(let a=0;a+2*d<45;a++)if(45<=a+3*d&&a+3*d<67){
    let lower=0,upper=0;for(const j of [a,a+d,a+2*d]){if(j<32)lower|=1<<j;else upper|=1<<(j-32);}
    triples.push([lower,upper,1<<(a+3*d-45)]);
  }
  if(triples.length!==169)throw Error('unary quadruples');
  const totals={bank:0,unary:0,hard:0,quick_groups:0,mixed_groups:0,quick_words:0,mixed_words:0};
  function list(id,w,x){const y=x+counts[id];if(!id||x>=hi||y<=lo)return;
    if(id===1){words[x-lo]=w;if(bank.has(w)){totals.bank++;return;}
      const a=w|0,b=Math.floor(w/2**32);let avail=2**22-1;
      for(const [l,h,p] of triples)if((a&l)===l&&(b&h)===h)avail&=~p;
      if((up[avail>>>3]>>>(avail&7))&1){hard[x-lo]=1;totals.hard++;}else totals.unary++;return;}
    list(low[id],w,x);list(high[id],w+2**level[id],x+counts[low[id]]);
  }list(root,0,0);
  let at=0,mixedMax=0,covered=0;
  function walk(id,a){const b=a+counts[id];if(!id||a>=hi||b<=lo)return;
    const tag=(raw[at>>>2]>>>(2*(at++&3)))&3;
    if(tag===2){if(id===1)throw Error('terminal split');walk(low[id],a);walk(high[id],a+counts[low[id]]);return;}
    if(tag>1||a<lo||b>hi)throw Error('incorrect route at '+a);
    let mask0=-1,mask1=8191,n=0;for(let i=a;i<b;i++)if(hard[i-lo]){n++;const w=words[i-lo];mask0&=w|0;mask1&=Math.floor(w/2**32);}
    if(tag===0){if(n)throw Error('nontrivial quick leaf');totals.quick_groups++;totals.quick_words+=b-a;}
    else {if(!n||!checker.excludes((mask0>>>0)+mask1*2**32))throw Error('uncertified common residual');totals.mixed_groups++;totals.mixed_words+=b-a;mixedMax=Math.max(mixedMax,b-a);covered+=n;}
  }walk(root,0);
  if(at!==receipt.counter.nodes||raw.length!==Math.ceil(at/4)||covered!==totals.hard||totals.quick_words+totals.mixed_words!==hi-lo||
    totals.quick_groups!==receipt.counter.quick_groups||totals.mixed_groups!==receipt.counter.cut_groups||mixedMax!==receipt.counter.maximum)throw Error('hybrid totals');
  return {lo,hi,tags:at,...totals,largest_mixed_group:mixedMax};
}
