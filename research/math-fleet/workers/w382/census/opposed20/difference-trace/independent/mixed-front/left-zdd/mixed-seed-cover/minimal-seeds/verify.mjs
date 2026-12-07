// Construct a separate fixed-weight diagram for each candidate weight.
// A query returns an actual listed subset; negative results check that no
// smaller proposed minimal mask is contained in any retained candidate.
function fixedDiagram(words,k){
  const masks=words.slice(),ids=new Uint32Array(words.length).fill(1);
  let lo=[0,0],hi=[0,0],bit=[-1,-1],need=[0,0],req0=[0,0],req1=[0,0],n=words.length;
  for(let b=0;b<45;b++){
    const dict=new Map(),v0=b<32?1<<b:0,v1=b>=32?1<<(b-32):0;let out=0;
    for(let i=0;i<n;){const v=masks[i],p=Math.floor(v/2);let a=0,c=0;
      if(v%2===0){a=ids[i++];if(i<n&&masks[i]===v+1)c=ids[i++];}else c=ids[i++];
      let row=a;if(c){const key=a*8388608+c;row=dict.get(key);if(row===undefined){row=lo.length;if(row>=8388608)throw Error('node-key width');
        if(a&&need[a]!==need[c]+1)throw Error('mixed subset arity');
        dict.set(key,row);lo.push(a);hi.push(c);bit.push(b);need.push(need[c]+1);
        req0.push(a?req0[a]&(req0[c]|v0):req0[c]|v0);req1.push(a?req1[a]&(req1[c]|v1):req1[c]|v1);}}
      masks[out]=p;ids[out++]=row;
    }n=out;
  }
  if(n!==1||need[ids[0]]!==k)throw Error('invalid source root');
  lo=Uint32Array.from(lo);hi=Uint32Array.from(hi);bit=Int8Array.from(bit);need=Uint8Array.from(need);
  req0=Int32Array.from(req0);req1=Int32Array.from(req1);
  const root=ids[0],scale=2**32,cache=1<<20,cm=cache-1,ci=new Uint32Array(cache),cl=ci.slice(),ch=new Uint16Array(cache),cv=new Float64Array(cache);
  const m0=Array.from({length:45},(_,i)=>i>=31?-1:2**(i+1)-1),m1=Array.from({length:45},(_,i)=>i<32?0:2**(i-31)-1),pow=Array.from({length:45},(_,i)=>2**i);
  const count={visits:0,hits:0,search:0};
  function pop(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return (((x+(x>>>4)&0xf0f0f0f)*0x1010101)>>>24);}
  function find(id,l,h){
    if(!id)return -1;if(id===1)return 0;count.visits++;
    if((l&req0[id])!==req0[id]||(h&req1[id])!==req1[id])return -1;
    const b=bit[id],left=l&m0[b],right=h&m1[b];
    if(pop(left)+pop(right)<need[id])return -1;
    let ix=Math.imul(id,0x9e3779b1)^Math.imul(left,0x85ebca6b)^Math.imul(right,0xc2b2ae35);ix=(ix^(ix>>>16))&cm;
    if(ci[ix]===id&&cl[ix]===(left>>>0)&&ch[ix]===right){count.hits++;return cv[ix];}
    count.search++;
    let found=-1;const on=b<32?(l&(1<<b)):(h&(1<<(b-32)));
    if(on){found=find(hi[id],l,h);if(found>=0)found+=pow[b];}
    if(found<0)found=find(lo[id],l,h);
    ci[ix]=id;cl[ix]=left>>>0;ch[ix]=right;cv[ix]=found;
    return found;
  }
  return {nodes:lo.length-2,count,witness:w=>find(root,w|0,Math.floor(w/scale))};
}

export function verifyMinimal(source,sizes,candidates,observe){
  const countBits=w=>{let n=0,l=w|0,h=Math.floor(w/2**32);while(l){l&=l-1;n++;}while(h){h&=h-1;n++;}return n;};
  const n=source.length,flags=new Uint8Array(n),weights=new Uint8Array(n),parent=new Uint32Array(n),by=Array.from({length:22},()=>[]);
  let next=0;for(let i=0;i<n;i++){
    if(i&&source[i]<=source[i-1])throw Error('unsorted source');
    const k=countBits(source[i]);weights[i]=k;
    if(source[i]===candidates[next]){flags[i]=1;parent[i]=i+1;by[k].push(source[i]);next++;}
  }if(next!==candidates.length)throw Error('candidate omitted from original source');
  function index(w){let a=0,b=n;while(a<b){const m=(a+b)>>>1;if(source[m]<w)a=m+1;else b=m;}if(source[a]!==w)throw Error('returned an unlisted subset');return a;}
  const evidence=[];
  for(let k=16;k<=20;k++){
    const model=fixedDiagram(Float64Array.from(by[k]),k),stat={weight:k,rows:by[k].length,model_nodes:model.nodes,queries:0,covered:0};
    for(let i=0;i<n;i++){if(weights[i]<=k||(!flags[i]&&parent[i]))continue;stat.queries++;
      const found=model.witness(source[i]);if(found<0)continue;
      const j=index(found);
      if(!flags[j]||weights[j]!==k||(BigInt(source[i])&BigInt(found))!==BigInt(found))throw Error('invalid projected witness');
      if(flags[i])throw Error('candidate is not minimal: '+source[i]+' covers '+found);
      parent[i]=j+1;stat.covered++;
    }
    stat.work={...model.count};evidence.push(stat);observe?.(stat);
  }
  const population=new Uint32Array(n),distances=[0,0,0,0,0,0];
  for(let i=0;i<n;i++){const j=parent[i]-1;if(j<0||!flags[j])throw Error('uncovered original seed '+source[i]);
    const delta=weights[i]-weights[j];if(delta<0||delta>5)throw Error('bad weight');distances[delta]++;population[j]+=sizes[i];}
  let top=0,wordCount=0;for(let i=0;i<n;i++){wordCount+=population[i];if(population[i]>population[top])top=i;}
  if(wordCount!==8247668)throw Error('word partition');
  return {parent,evidence,distances,words:wordCount,maximum:[source[top],population[top]],minimal:candidates.length};
}
