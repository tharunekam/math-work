/** Cover one interval by its exact maximum masks with disjoint violated progressions. */
export function intervalMaxCover(width,seedText,threshold,wordsText){
  const bits=Array.from({length:width},(_,i)=>1n<<BigInt(i)),full=(1n<<BigInt(width))-1n;
  const seed=BigInt(seedText),words=wordsText.map(BigInt),rows=[];
  const pop=x=>{let n=0;while(x){x&=x-1n;n++;}return n;};
  const indices=x=>bits.map((b,i)=>x&b?i:-1).filter(i=>i!==-1);
  for(let d=1;3*d<width;d++)for(let a=0;a+3*d<width;a++)rows.push(bits[a]|bits[a+d]|bits[a+2*d]|bits[a+3*d]);
  const used=new Set();let branches=0,hits=0,caps=0;
  function go(on,off){
    for(let k=0;k<words.length;k++)if((words[k]&on)===words[k]){hits++;used.add(k);return {hit:k};}
    let possible=full&~off;
    for(const m of rows){const rem=m&~on;
      if(!rem){caps++;return {pool:'0',groups:[]};}
      if(!(rem&(rem-1n)))possible&=~rem;
    }
    const need=pop(possible)-threshold+1;
    if(need<=0){caps++;return {pool:String(possible),groups:[]};}
    const groups=[...new Set(rows.filter(e=>(e&possible)===e).map(e=>e&~on))];
    const freq=Array(width).fill(0);
    const items=groups.map(g=>({g,points:indices(g),n:pop(g)}));
    for(const x of items)for(const i of x.points)freq[i]+=2**(5-x.n);
    for(const x of items)x.weight=x.points.reduce((a,i)=>a+freq[i],0);
    for(const sign of [1,-1]){
      items.sort((a,b)=>a.n-b.n||sign*(a.weight-b.weight)||a.points[0]-b.points[0]);
      let taken=0n,picked=[];
      for(const x of items)if(!(taken&x.g)){taken|=x.g;picked.push(x.points);}
      if(picked.length>=need){caps++;return {pool:String(possible),groups:picked.slice(0,need)};}
    }
    const j=indices(possible&~on).sort((a,b)=>freq[b]-freq[a]||a-b)[0];
    if(j===undefined)throw Error('unlisted maximum');
    branches++;return {site:j,no:go(on,off|bits[j]),yes:go(on|bits[j],off)};
  }
  const tree=go(seed,0n);
  if(used.size!==words.length)throw Error('an extremizer has no covering branch');
  return {width,seed:seedText,threshold,words:wordsText,branches,hits,caps,tree};
}
