export function rankedCover(item,depth,price) {
  const [at,rows,pivot,before,after,raw]=item, required=before^after;
  const top=new Map();
  function explore(v,used,left,initial) {
    let steps=0,pending=initial;
    function visit(x,taken,r) {
      steps++;
      let row=rows[x]&~taken;
      if(r===1){pending&=~row;return;}
      while(row&&pending){const y=31-Math.clz32(row),bit=1<<y;row^=bit;visit(y,taken|bit,r-1);}
    }
    visit(v,used,left);return [pending,steps];
  }
  function enumerate(v,used,k,word,radix) {
    if(k===0){
      const [pending,steps]=explore(v,used,15-depth,before),hit=before^pending;
      if(hit){
        const cost=steps+depth+price*(4+Math.ceil(Math.log2(2+word)));
        const prior=top.get(hit);
        if(!prior||prior.cost>cost)top.set(hit,{cost,word,v,used});
      }
      return;
    }
    const a=[];for(let row=rows[v]&~used;row;){const x=31-Math.clz32(row);row^=1<<x;a.push(x);}
    if(!Number.isSafeInteger(radix*a.length))throw Error(\'Unsafe branch-radix product\');
    for(let slot=0;slot<a.length;slot++){const q=a[slot];enumerate(q,used|1<<q,k-1,word+slot*radix,radix*a.length);}
  }
  if(required)enumerate(pivot,1<<pivot,depth,0,1);
  const dp=new Map([[0,{cost:0,choices:[]}]]);
  for(const [hit,one] of top){
    for(const [old,state] of [...dp]){const to=old|hit, cost=state.cost+one.cost;
      if(!dp.has(to)||dp.get(to).cost>cost)dp.set(to,{cost,choices:[...state.choices,one]});
    }
  }
  if(!dp.has(required))throw Error('No exact split cover');
  const choices=dp.get(required).choices.sort((a,b)=>a.word-b.word);
  let pending=before,operations=0;
  for(const one of choices){
    let v=pivot,used=1<<v,word=one.word;
    for(let d=0;d<depth;d++){
      const a=[];for(let row=rows[v]&~used;row;){const x=31-Math.clz32(row);row^=1<<x;a.push(x);}
      const n=a.length;if(!n)throw Error('No selected real step');
      v=a[word%n];used|=1<<v;word=Math.floor(word/n);
    }
    if(v!==one.v||used!==one.used||word!==0)throw Error('Prefix rank readback');
    const [after,cost]=explore(v,used,15-depth,pending);pending=after;operations+=depth+cost;
  }
  if(pending!==after)throw Error('Removed targets changed');
  return [at,raw,choices.map(x=>x.word),operations];
}

export function bench(rows,rich,codes,price=0) {
  const freq=new Map, wf=new Map,sets=new Map,select=new Map(rows.map(r=>[r[0],r])),inc=(m,k)=>m.set(k,1+(m.get(k)||0));
  let visits=10634480,chosen=0,wordN=0,wordsSum=0,headBits=0;for(const [tag,,,at] of rich){const r=select.get(at);if(r && r[1]-r[3]>price*Math.max(1,r[2].length)){visits-=r[1]-r[3];chosen++;wordN+=r[2].length;inc(freq,tag+64*(r[2].length+1));inc(sets,r[2].join(','));for(const k of r[2])inc(wf,k);}else inc(freq,tag);}
  const H=m=>m.size?[...codes(m)].reduce((s,[k,b])=>s+m.get(k)*b,0):0;
  wordsSum=H(wf);headBits=H(freq);
  const tables=Math.ceil((headBits+wordsSum)/8)+30933+6783+Math.ceil(12*wf.size/8)+Math.ceil(10*freq.size/8);
  return {visits,chosen,wordN,sets:sets.size,words:wf.size,headBits,wordsSum,delta:tables-(33095+44293+6384),estimatedRaw:tables};
}
