/** Certify all maximum right masks after retaining only a prescribed left seed. */
export function coverMaximizers(seedText, wanted, witnessText) {
  const seed=BigInt(seedText),half=(1n<<45n)-1n;
  const bits=Array.from({length:45},(_,i)=>1n<<BigInt(i));
  const pop=w=>{let n=0;while(w){w&=w-1n;n++;}return n;};
  const list=w=>bits.map((b,i)=>w&b?i:-1).filter(i=>i>=0);
  const edges=new Set();
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
    let l=0n,r=0n;for(let j=0;j<4;j++){const k=a+j*d;if(k<45)l|=bits[k];else r|=bits[k-45];}
    if((l&seed)===l){if(!r)throw Error('invalid fixed left seed');edges.add(r);}
  }
  const rows=[...edges],words=witnessText.map(BigInt);
  for(const w of words)if(pop(w)!==wanted||rows.some(e=>(e&w)===e))throw Error('invalid maximum');
  if(new Set(words).size!==words.length)throw Error('duplicate maximum');
  let nodes=0,hits=0,leaves=0,branches=0,maxDepth=0;
  const used=new Set();
  function go(on,off,depth){
    nodes++;maxDepth=Math.max(maxDepth,depth);
    for(let i=0;i<words.length;i++)if((on&words[i])===words[i]){
      hits++;used.add(i);return {hit:i};
    }
    let available=half&~off,blocked=false;
    for(const e of rows){
      if(e&off)continue;
      const rest=e&~on;
      if(rest===0n){blocked=true;break;}
      if((rest&(rest-1n))===0n)available&=~rest;
    }
    if(blocked){leaves++;return {pool:'0',groups:[]};}
    const full=seed|(available<<45n);
    const required=pop(available)-wanted+1;
    if(required<=0){leaves++;return {pool:String(full),groups:[]};}
    const constraints=new Set();
    for(const e of rows)if(!(e&~available))constraints.add(e&~on);
    const options=[...constraints].map(e=>({e,size:pop(e),sites:list(e)}));
    const freq=Array(45).fill(0);
    for(const o of options)for(const i of o.sites)freq[i]+=2**(5-o.size);
    for(const o of options)o.weight=o.sites.reduce((a,i)=>a+freq[i],0);
    let best=[];
    for(let trial=0;trial<4;trial++){
      options.sort((a,b)=>a.size-b.size ||
        (trial%2===0?a.weight-b.weight:b.weight-a.weight) ||
        (trial<2?a.sites[0]-b.sites[0]:b.sites[0]-a.sites[0]));
      let taken=0n,groups=[];
      for(const o of options)if(!(taken&o.e)){taken|=o.e;groups.push(o.sites);}
      if(groups.length>best.length)best=groups;
      if(best.length>=required){
        leaves++;return {pool:String(full),groups:best.slice(0,required).map(g=>g.map(i=>i+45))};
      }
    }
    const next=list(available&~on).sort((a,b)=>freq[b]-freq[a]||a-b)[0];
    if(next===undefined)throw Error('unrecorded maximizer '+String(on));
    branches++;
    return {site:45+next,no:go(on,off|bits[next],depth+1),yes:go(on|bits[next],off,depth+1)};
  }
  const tree=go(0n,0n,0);
  if(used.size!==words.length)throw Error('missing realizing branch');
  return {seed:String(seed),wanted,words:witnessText,nodes,hits,leaves,branches,maxDepth,tree};
}
