/** Compute exact free completions of a fixed physical seed, including every maximum. */
export function maximumExtensions(seedText,width=90) {
  const seed=BigInt(seedText),full=(1n<<BigInt(width))-1n;
  const bit=Array.from({length:width},(_,i)=>1n<<BigInt(i));
  const index=new Map(bit.map((b,i)=>[b,i]));
  const size=x=>{let r=0;while(x){x&=x-1n;r++;}return r;};
  const original=[];
  for(let d=1;3*d<width;d++)for(let a=0;a+3*d<width;a++){
    const e=bit[a]|bit[a+d]|bit[a+2*d]|bit[a+3*d];
    if((e&seed)===e)throw Error('seed contains a progression');
    original.push(e);
  }
  let nodes=0,components=0,forced=0,cacheHits=0;
  const memo=new Map();
  function normalize(pool,edges){
    if(edges.some(e=>!e))throw Error('forced inconsistent set');
    let excluded=0n;
    for(const e of edges)if((e&(e-1n))===0n)excluded|=e;
    pool&=~excluded;
    const ordered=[...new Set(edges.filter(e=>!(e&excluded)))].sort((a,b)=>size(a)-size(b)||(a<b?-1:a>b?1:0));
    const minimal=[], smaller=[];
    let oldWidth=0,level=[];
    for(const e of ordered){
      const w=size(e);
      if(w!==oldWidth){smaller.push(...level);level=[];oldWidth=w;}
      if(!smaller.some(f=>(f&e)===f)){minimal.push(e);level.push(e);}
    }
    let seen=0n;for(const e of minimal)seen|=e;
    const isolated=pool&~seen;
    return {isolated,pool:seen,edges:minimal};
  }
  function decomposition(pool,rows){
    let todo=pool;
    const blocks=[];
    while(todo){
      let c=todo&-todo;
      for(let changed=true;changed;){
        const old=c;for(const e of rows)if(e&c)c|=e;changed=c!==old;
      }
      blocks.push(c);todo&=~c;
    }
    return blocks;
  }
  function choose(pool,rows){
    const freq=Array(width).fill(0);
    for(const e of rows)for(let m=e;m;m&=m-1n)freq[index.get(m&-m)]+=2**(8-2*size(e));
    let best=-1,which=0n;for(let m=pool;m;m&=m-1n){const b=m&-m,f=freq[index.get(b)];if(f>best){which=b;best=f;}}
    return which;
  }
  function split(pool,edges,b){
    const rest=pool&~b,no=normalize(rest,edges.filter(e=>!(e&b))),yes=normalize(rest,edges.map(e=>e&~b));
    return [no,yes];
  }
  function solve(state){
    const {isolated,pool,edges}=state;
    const extra=size(isolated);
    if(pool===0n)return extra;
    const key=edges.join(',');
    if(memo.has(key)){cacheHits++;return extra+memo.get(key);}
    nodes++;forced+=extra;
    let ans=0;
    const blocks=decomposition(pool,edges);
    if(blocks.length>1){
      components++;for(const c of blocks)ans+=solve({isolated:0n,pool:c,edges:edges.filter(e=>Boolean(c&e))});
    }else{
      const b=choose(pool,edges),[no,yes]=split(pool,edges,b);
      ans=Math.max(solve(no),1+solve(yes));
    }
    memo.set(key,ans);
    return extra+ans;
  }
  function realize(state){
    const {isolated,pool,edges}=state;
    if(!pool)return [isolated];
    const blocks=decomposition(pool,edges);
    if(blocks.length>1){
      let result=[isolated];
      for(const c of blocks){
        const more=realize({isolated:0n,pool:c,edges:edges.filter(e=>Boolean(c&e))});
        result=result.flatMap(x=>more.map(y=>x|y));
      }
      return result;
    }
    const b=choose(pool,edges),[no,yes]=split(pool,edges,b),target=solve(state)-size(isolated);
    const result=[];
    if(solve(no)===target)for(const r of realize(no))result.push(isolated|r);
    if(1+solve(yes)===target)for(const r of realize(yes))result.push(isolated|r|b);
    return result;
  }
  const root=normalize(full&~seed,original.map(e=>e&~seed));
  const optimum=size(seed)+solve(root),words=realize(root).map(w=>w|seed).sort((a,b)=>a<b?-1:a>b?1:0);
  if(new Set(words).size!==words.length||!words.every(w=>size(w)===optimum&&(w&seed)===seed&&original.every(e=>(w&e)!==e)))throw Error('bad extremizer');
  return {seed:seedText,width,optimum,words:words.map(String),subproblems:nodes,cacheHits,components};
}
