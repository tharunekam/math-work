import {readFileSync, writeFileSync} from "node:fs";
function capacity20() {
  const best = new Uint8Array(1<<20);
  const edges = Array.from({length:20},()=>[]);
  for(let d=1;3*d<20;d++) for(let a=0;a+3*d<20;a++)
    edges[a+3*d].push((1<<a)|(1<<(a+d))|(1<<(a+2*d)));
  for(let word=1;word<best.length;word++) {
    const last=31-Math.clz32(word), bit=1<<last, prev=word^bit;
    const old=best[prev], size=prev===0?0:pop32(prev);
    if(old===size && !edges[last].some(edge=>(prev&edge)===edge)) best[word]=old+1;
    else {
      let value=0, bits=word;
      while(bits){const b=bits&-bits;value=Math.max(value,best[word^b]);bits^=b;}
      best[word]=value;
    }
  }
  return best;
}
function pop32(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
const N=90, full=(1n<<90n)-1n, bs=Array.from({length:N},(_,j)=>1n<<BigInt(j));
const aps=[];
for(let d=1;3*d<N;d++)for(let a=0;a+3*d<N;a++){
  const row=[a,a+d,a+2*d,a+3*d];aps.push(row);
}
function forbidden(w){
  let blocked=0n;
  for(let d=1n;3n*d<90n;d++){
    const l=w<<d,r=w>>d,l2=l<<d,r2=r>>d;
    blocked|=(r&r2&(r2>>d))|(l&r&r2)|(l2&l&r)|(l2&l&(l2<<d));
  }
  return blocked&full;
}
function tiling(cap,word,trace){
  const seg=new Uint32Array(4);
  seg[0]=Number(word&0xffffffffn);seg[1]=Number(word>>32n&0xffffffffn);seg[2]=Number(word>>64n);
  const dp=new Uint8Array(N+1), choice=new Uint8Array(N);
  for(let i=N-1;i>=0;i--){
    let v=255,at=0,shift=i&31,k=i>>5;
    const window=shift?((seg[k]>>>shift)|(seg[k+1]<<(32-shift))):seg[k];
    for(let n=Math.min(20,N-i);n>=1;n--){
      const cost=cap[window&((1<<n)-1)]+dp[i+n];if(cost<v){v=cost;at=n;}
    }
    dp[i]=v;choice[i]=at;
  }
  if(!trace) return dp[0];
  const p=[];for(let i=0;i<N;i+=choice[i])p.push(choice[i]);
  return [dp[0],p];
}
function buildPlan(cap,key,fixed,attainer,win,budget=3000000){
  const unroll=w=>{const a=[];for(let i=0;i<N;i++)if(w&bs[i])a.push(i);return a;};
  const bank=[],index=new Map(),codes=[];let maxDepth=0,leaves=0,contained=0;
  function visit(on,off,depth){
    if(codes.length>=budget) throw Error('node budget for '+key);
    maxDepth=Math.max(maxDepth,depth);
    const av=full&~(off|forbidden(on)),[up,parts]=tiling(cap,av,true);
    if(up<=39){
      const sig=parts.toString();if(!index.has(sig)){index.set(sig,bank.length);bank.push(parts);}
      codes.push(32768+index.get(sig));leaves++;return;
    }
    if(win && (av&~win)===0n){codes.push(65535);leaves++;contained++;return;}
    const free=unroll(av&~on),st=new Uint8Array(N),scores=new Uint16Array(N);
    if(!free.length)throw Error('unexpected population '+on);
    for(const j of free)st[j]=1;
    for(const j of unroll(on))st[j]=2;
    for(const row of aps){const [a,b,c,d]=row;if(!st[a]||!st[b]||!st[c]||!st[d]) continue;
      const used=st[a]+st[b]+st[c]+st[d]-4, weight=[1,5,32][used];
      for(const j of row)if(st[j]===1)scores[j]+=weight;
    }
    free.sort((a,b)=>scores[b]-scores[a]||a-b);
    let rank=Infinity,point=-1;
    for(const j of free.slice(0,4)){
      const no=tiling(cap,av&~bs[j],false),yes=tiling(cap,av&~forbidden(on|bs[j]),false);
      const value=32*Math.max(no,yes)+no+yes-scores[j]/10000;
      if(value<rank){rank=value;point=j;}
    }
    codes.push(point);visit(on,off|bs[point],depth+1);visit(on|bs[point],off,depth+1);
  }
  visit(fixed,0n,0);
  if(contained!==Number(Boolean(win)))throw Error('unexpected exceptional count '+contained);
  return {parity_prefix:key,fixed:fixed.toString(),attainer:attainer.toString(),...(win?{winner:win.toString()}:{}),target:39,nodes:codes.length,leaves,max_depth:maxDepth,partitions:bank,codes};
}
function independentlyCheck(plan) {
  const cap=new Uint8Array(1<<20);
  for(let w=1;w<cap.length;w++){
    let legal=true;
    for(let d=1;3*d<20;d++)if(w&(w>>d)&(w>>(2*d))&(w>>(3*d))){legal=false;break;}
    if(legal)cap[w]=w.toString(2).replace(/0/g,'').length;
  }
  for(let j=0;j<20;j++)for(let start=0,b=1<<j;start<cap.length;start+=2*b)
    for(let w=start+b;w<start+2*b;w++)cap[w]=Math.max(cap[w],cap[w-b]);
  const width=90, bits=Array.from({length:width},(_,j)=>1n<<BigInt(j)), all=(1n<<90n)-1n;
  const rows=[];for(let a=0;a<width;a++)for(let d=1;a+3*d<width;d++)
    rows.push(bits[a]|bits[a+d]|bits[a+2*d]|bits[a+3*d]);
  const root=BigInt(plan.fixed),win=BigInt(plan.winner??0),example=BigInt(plan.attainer);
  let expected=0n;for(let j=0;j<23;j++)if(plan.parity_prefix&(1<<j))expected|=bits[2*j];
  if(root!==expected||root.toString(2).replace(/0/g,'').length!==14)throw Error('incorrect seed');
  if(example&~all || (example&root)!==root || rows.some(r=>(example&r)===r)
      || example.toString(2).replace(/0/g,'').length!==(win?40:39))throw Error('invalid attainer');
  const chunks=Array.from({length:width},()=>[]);
  for(const row of rows) for(let i=0;i<width;i++) if(row&bits[i])chunks[i].push(row^bits[i]);
  function add(on,av,j){for(const t of chunks[j]){const missing=t&~on;if(missing&&!(missing&(missing-1n)))av&=~missing;}return av;}
  let initial=all;
  for(let j=0;j<width;j++)if(root&bits[j])initial=add(root,initial,j);
  let used=0,leaves=0,contained=0,depth=0;
  function singleton(on,av,n){
    depth=Math.max(depth,n);
    if(used>=plan.codes.length)throw Error('short certificate');
    const code=plan.codes[used++];
    if(code===65535){if(!win||(av&~win)!==0n)throw Error('invalid containment');contained++;leaves++;return;}
    if(code>=32768){
      const p=plan.partitions[code-32768];if(!p)throw Error('invalid cut index');
      let i=0,sum=0;for(const k of p){if(!Number.isInteger(k)||k<1||k>20)throw Error('width');
        sum+=cap[Number(av>>BigInt(i)&((1n<<BigInt(k))-1n))];i+=k;}
      if(i!==width||sum>39)throw Error('invalid population leaf '+sum);leaves++;return;
    }
    if(!Number.isInteger(code)||code<0||code>=90||!(av&bits[code])||on&bits[code])throw Error('invalid fork');
    singleton(on,av&~bits[code],n+1);
    singleton(on|bits[code],add(on|bits[code],av,code),n+1);
  }
  singleton(root,initial,0);
  if(used!==plan.codes.length||used!==plan.nodes||leaves!==plan.leaves||depth!==plan.max_depth
      ||used!==2*leaves-1||contained!==Number(Boolean(win)))throw Error('inconsistent full tree');
  return {key:plan.parity_prefix,nodes:used,leaves,depth,partitions:plan.partitions.length,contained};
}

const [mode,path,censusPath,keyText]=process.argv.slice(2);
if(mode==="generate"){
  const census=JSON.parse(readFileSync(censusPath,"utf8")),key=Number(keyText),i=census.initial_masks.indexOf(key);
  if(i<0)throw Error("not a fourteen-site prefix");
  const row=census.levels["39"][i],exception=BigInt(census.levels["40"][i].answers[0]??0);
  const result=buildPlan(capacity20(),key,BigInt(row.seed),exception||BigInt(row.answers[0]),exception);
  console.log(JSON.stringify(independentlyCheck(result)));
  writeFileSync(path,JSON.stringify(result)+"\n");
}else if(mode==="replay"){
  const result=independentlyCheck(JSON.parse(readFileSync(path,"utf8")));
  console.log(JSON.stringify(result));
}else throw Error("expected generate or replay");
