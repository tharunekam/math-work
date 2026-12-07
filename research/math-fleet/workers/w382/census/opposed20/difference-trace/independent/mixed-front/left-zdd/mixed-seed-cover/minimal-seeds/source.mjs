export function originalSeeds(tree,read,rows){
  const {low,high,counts,level}=tree,root=low.length-1;
  const total=rows.reduce((n,r)=>n+r.counts.closed,0),seeds=new Float64Array(total),sizes=new Uint8Array(total);
  const must=new Float64Array(low.length);let ix=0;
  for(let id=2;id<low.length;id++){
    const a=low[id],v=2**level[id]+must[high[id]];
    must[id]=a?(((v|0)&(must[a]|0))>>>0)+(Math.floor(v/2**32)&Math.floor(must[a]/2**32))*2**32:v;
  }
  for(let j=0;j<rows.length;j++){const r=rows[j],bytes=read(j);let pos=0;
    function consume(id,base,a){const n=counts[id],end=a+n;if(!id||a>=r.hi||end<=r.lo)return;
      const t=(bytes[pos>>>2]>>>(2*(pos++&3)))&3;
      if(t===0)return;
      if(t===1){if(n<1||n>127)throw Error('unsupported uniform group');seeds[ix]=base+must[id];sizes[ix++]=n;return;}
      if(t!==2||id===1)throw Error('invalid source plan');
      consume(low[id],base,a);consume(high[id],base+2**level[id],a+counts[low[id]]);
    }consume(root,0,0);if(pos!==r.nodes)throw Error('source tag count');
  }if(ix!==total)throw Error('incomplete source');return {seeds,sizes};
}

export function reduceSeeds(seeds,sizes,depth=2){
  if(depth<1||depth>3)throw Error('depth must be 1, 2 or 3');
  const length=seeds.length,slots=new Uint32Array(2**Math.ceil(Math.log2(2*length))),mask=slots.length-1;
  function hash(x){let h=((x|0)^Math.imul(Math.floor(x/2**32),0x9e3779b9))>>>0;
    h=Math.imul(h^(h>>>16),0x85ebca6b);h=Math.imul(h^(h>>>13),0xc2b2ae35);return (h^(h>>>16))&mask;}
  function find(x){let h=hash(x);for(;;){const a=slots[h];if(!a)return -1;if(seeds[a-1]===x)return a-1;h=(h+1)&mask;}}
  const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
  const weight=new Uint8Array(length),roots=new Uint32Array(length),direct=new Uint32Array(length);
  for(let i=0;i<length;i++){const x=seeds[i];let h=hash(x);while(slots[h]){if(seeds[slots[h]-1]===x)throw Error('duplicate original common seed');h=(h+1)&mask;}
    slots[h]=i+1;weight[i]=pop(x|0)+pop(Math.floor(x/2**32));roots[i]=i;direct[i]=i;}
  const stats=[],rank=new Float64Array(45);let retained=0;
  for(let w=16;w<=21;w++){const h={weight:w,seeds:0,original_words:0,retained:0,retained_words:0,by_distance:[0,0,0,0],tested:[0,0,0,0]};
    for(let i=0;i<length;i++){if(weight[i]!==w)continue;h.seeds++;h.original_words+=sizes[i];
      const x=seeds[i];let k=0,l=x>>>0,u=Math.floor(x/2**32);while(l){const b=l&-l;l=(l^b)>>>0;rank[k++]=b>>>0;}while(u){const b=u&-u;u^=b;rank[k++]=b*2**32;}
      if(k!==w)throw Error('weight');
      let found=-1,d=0;
      if(w>16){for(let a=0;a<k&&found<0;a++){h.tested[1]++;found=find(x-rank[a]);}if(found>=0)d=1;}
      if(found<0&&depth>=2&&w>=18){for(let a=0;a<k&&found<0;a++)for(let b=a+1;b<k&&found<0;b++){h.tested[2]++;found=find(x-rank[a]-rank[b]);}if(found>=0)d=2;}
      if(found<0&&depth>=3&&w>=19){for(let a=0;a<k&&found<0;a++)for(let b=a+1;b<k&&found<0;b++)for(let c=b+1;c<k&&found<0;c++){h.tested[3]++;found=find(x-rank[a]-rank[b]-rank[c]);}if(found>=0)d=3;}
      h.by_distance[d]++;if(found<0){h.retained++;retained++;h.retained_words+=sizes[i];continue;}
      if(weight[found]>=w)throw Error('nondecreasing routing');
      const target=roots[found];
      if((BigInt(seeds[target])&BigInt(x))!==BigInt(seeds[target]))throw Error('invalid implication');
      roots[i]=target;direct[i]=found;
    }stats.push(h);
  }
  const helped=new Uint32Array(length);let classified=0;
  for(let i=0;i<length;i++){const j=roots[i];if(roots[j]!==j||roots[direct[i]]!==j)throw Error('broken closure');helped[j]+=sizes[i];classified+=sizes[i];}
  let top=0,sum=0;for(let i=0;i<length;i++){sum+=helped[i];if(helped[i]>helped[top])top=i;}
  if(sum!==classified||classified!==8247668)throw Error('original word coverage');
  return {roots,direct,weight,stats,retained,maximum:[seeds[top],helped[top]],classified};
}
