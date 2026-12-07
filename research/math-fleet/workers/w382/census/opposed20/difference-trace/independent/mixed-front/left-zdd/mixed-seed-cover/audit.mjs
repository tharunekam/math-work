// Independent physical replay of shared left seeds and actual bank membership.
// Positive masks are literal physical sites 45..66. All crossing progressions
// are generated from quadruples, separately from the seed-cover producer.
export function physicalUpper23(){
  const cap=new Uint8Array(2**23);
  for(let m=1;m<cap.length;m++){
    let d=1,first=0;
    while(3*d<23 && !(first=m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d))))d++;
    if(first){
      const b=first&-first;
      cap[m]=Math.max(cap[m^b],cap[m^(b<<d)],cap[m^(b<<(2*d))],cap[m^(b<<(3*d))]);
    }else cap[m]=cap[m>>>1]+(m&1);
  }
  return cap;
}

function crossingRows(){
  const groups=[[],[],[],[]];
  for(let d=1;3*d<67;d++)for(let a=0;a<45&&a+3*d<67;a++){
    const q=[a,a+d,a+2*d,a+3*d],l=q.filter(x=>x<45);
    if(l.length===4)continue;
    const low=l.reduce((v,x)=>x<32?v|(1<<x):v,0);
    const high=l.reduce((v,x)=>x>=32?v|(1<<(x-32)):v,0);
    const near=q.filter(x=>x>=45).reduce((v,x)=>v|(1<<(x-45)),0);
    groups[l.length].push([low,high,near]);
  }
  return groups;
}

function band(w,a){
  const j=Math.floor(a/32),b=a-j*32;
  const lo=j>=0&&j<3?w[j]:0;
  if(!b)return lo;
  const hi=j+1>=0&&j+1<3?w[j+1]:0;
  return (lo>>>b)|(hi<<(32-b));
}
function allowed(w,a,length){
  let forbid=0;
  for(let d=1;3*d<90;d++){
    const m1=band(w,a-d),m2=band(w,a-2*d),m3=band(w,a-3*d);
    let blocked=m1&m2&m3;
    if(a===45){
      const p1=band(w,a+d),p2=band(w,a+2*d),p3=band(w,a+3*d);
      blocked|=(m1&m2&p1)|(m1&p1&p2)|(p1&p2&p3);
    }
    forbid|=blocked;
  }
  return ((1<<length)-1)&~forbid;
}

export function physicalCuts(positive,cap=physicalUpper23(),observer){
  const universe=1<<22,on=new Uint8Array(universe),q=crossingRows();
  if(q[1].length!==40||q[2].length!==121||q[3].length!==169)throw Error('crossing geometry');
  const pe=new Uint16Array(universe),po=new Uint16Array(universe);
  for(let m=1;m<universe;m++){pe[m]=(pe[m>>>2]<<1)|(m&1);po[m]=(po[m>>>2]<<1)|((m>>>1)&1);}
  const n=positive.length,block=Math.ceil(n/32),ev=new Uint32Array(2048*block),od=ev.slice();
  const hit0=new Int32Array(n),hit1=hit0.slice(),edges=Array.from({length:4},()=>new Uint32Array(n));
  for(let i=0;i<n;i++){
    const m=positive[i];if(on[m])throw Error('duplicate positive footprint');on[m]=1;
    ev[pe[m]*block+(i>>>5)]|=1<<(i&31);od[po[m]*block+(i>>>5)]|=1<<(i&31);
    for(const [low,high,part] of q[1])if((m&part)===part){hit0[i]|=low;hit1[i]|=high;}
    for(let k=0;k<q[2].length;k++){const part=q[2][k][2];if((m&part)===part)edges[k>>>5][i]|=1<<(k&31);}
  }
  for(let b=1;b<universe;b*=2)for(let a=0;a<universe;a+=2*b)
    for(let i=a;i<a+b;i++)on[i+b]|=on[i];
  for(let b=1;b<2048;b*=2)for(let a=0;a<2048;a+=2*b)
    for(let h=a;h<a+b;h++)for(let i=h*block;i<(h+1)*block;i++){
      ev[i+b*block]|=ev[i];od[i+b*block]|=od[i];
    }
  const oddBlocks=Array.from({length:2048},(_,h)=>{const r=[];
    for(let j=0;j<block;j++)if(od[h*block+j])r.push(j);return r;});
  const counts={seeds:0,empty_upward:0,candidates:0,physical_prefixes:0};
  const w=new Int32Array(3),conflict=new Int32Array(4);
  function excludes(seed){
    counts.seeds++;observer?.begin(seed);
    const lo=seed|0,hi=Math.floor(seed/2**32);
    let available=universe-1;
    for(const [l,h,mask] of q[3])if((lo&l)===l&&(hi&h)===h)available&=~mask;
    if(!on[available]){counts.empty_upward++;return true;}
    conflict.fill(0);
    for(let k=0;k<q[2].length;k++){
      const [l,h]=q[2][k];if((lo&l)===l&&(hi&h)===h)conflict[k>>>5]|=1<<(k&31);
    }
    const e=pe[available]*block,o=po[available]*block;
    for(const j of oddBlocks[po[available]]){
      let selected=(ev[e+j]&od[o+j])>>>0;
      while(selected){
        const bit=selected&-selected,i=32*j+31-Math.clz32(bit);selected=(selected^bit)>>>0;counts.candidates++;
        if((hit0[i]&lo)||(hit1[i]&hi)||(edges[0][i]&conflict[0])||(edges[1][i]&conflict[1])||
            (edges[2][i]&conflict[2])||(edges[3][i]&conflict[3]))continue;
        counts.physical_prefixes++;const p=positive[i];
        w[0]=lo;w[1]=hi|(p<<13);w[2]=p>>>19;
        const near=allowed(w,45,22),far=allowed(w,67,23);
        if((near&p)!==p)throw Error('inconsistent physical prefix '+seed+','+p);
        const first=cap[near]+cap[far];
        if(observer||first>=20){
          const second=cap[near+(far%2)*2**22]+cap[far>>>1];
          observer?.prefix(p,first,second);
          if(first>=20&&second>=20)return false;
        }
      }
    }
    return true;
  }
  return {excludes,counts};
}

export function physicalAudit(tree,bankWords,checker,covered){
  const {low,high,counts,level}=tree,root=low.length-1;
  const must=new Float64Array(low.length);
  for(let id=2;id<low.length;id++){
    const a=low[id],b=high[id],v=2**level[id]+must[b];
    must[id]=a?(((v|0)&(must[a]|0))>>>0)+(Math.floor(v/2**32)&Math.floor(must[a]/2**32))*2**32:v;
  }
  const bank=new Set(bankWords);
  if(bank.size!==33840||counts[root]!==8281508)throw Error('incorrect universes');
  const occupied=new Uint8Array(Math.ceil(counts[root]/8));
  let ix=0,total=0;
  function enumerate(id,word){
    if(!id)return;
    if(id===1){if(bank.has(word))occupied[ix>>>3]|=1<<(ix&7);ix++;return;}
    enumerate(low[id],word);enumerate(high[id],word+2**level[id]);
  }enumerate(root,0);
  for(const byte of occupied){let m=byte;while(m){m&=m-1;total++;}}
  if(ix!==counts[root]||total!==bank.size)throw Error('bank membership');
  function range(raw,r){
    let at=0,bankCount=0,cuts=0,mixedWords=0,maximum=0;const before={...checker.counts};
    function rec(id,base,a){
      const stop=a+counts[id];
      if(!id||r.hi<=a||r.lo>=stop)return;
      const tag=(raw[at>>>2]>>(2*(at++&3)))&3;
      if(tag===2){if(id===1)throw Error('split leaf');rec(low[id],base,a);rec(high[id],base+2**level[id],a+counts[low[id]]);return;}
      if(tag>1||a<r.lo||stop>r.hi)throw Error('illegal terminal');
      for(let j=a;j<stop;j++)if(((occupied[j>>>3]>>>(j&7))&1)!==1-tag)throw Error('bank partition');
      if(!tag){bankCount+=stop-a;return;}
      if(!checker.excludes(base+must[id]))throw Error('open physical seed '+(base+must[id]));
      covered?.(base+must[id],a,stop);
      cuts++;mixedWords+=stop-a;maximum=Math.max(maximum,stop-a);
    }
    rec(root,0,0);if(at!==r.nodes||raw.length!==Math.ceil(at/4)||(at%4&&raw[raw.length-1]>>(2*(at%4))))throw Error('tag encoding');
    if(bankCount+mixedWords!==r.hi-r.lo||bankCount!==r.counts.bank||cuts!==r.counts.closed||mixedWords!==r.counts.closed_words)throw Error('domain totals');
    return {lo:r.lo,hi:r.hi,tags:at,bank_words:bankCount,mixed_words:mixedWords,shared_cuts:cuts,maximum,
      geometric_work:Object.fromEntries(Object.keys(before).map(k=>[k,checker.counts[k]-before[k]]))};
  }
  return {range};
}
