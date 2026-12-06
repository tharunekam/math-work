export function testIntervalSupports(generator,boards) {
  let recovered=0,events=0;
  for(const b of boards)for(const axis of [0,1]){
    if(b.labels.length>30)continue;
    const labels=b.labels.slice().sort((a,b)=>b-a),gate=generator(labels);
    const s=b.tiles.map(([k,x,y,w,h])=>axis?[k,x,h,w]:[k,y,w,h]);
    for(const first of [...new Set(s.map(x=>x[1]))].filter(x=>x>0)) {
      let rem=0;const end=new Int16Array(b.side+1),cache=new Map;
      for(const [k,sy,w,h] of s){if(sy<first)end[sy+h]+=w;else rem|=1<<labels.indexOf(k);}
      const can=(m,n)=>{
        if(!cache.has(m)){let v=1n;for(let i=0;i<labels.length;i++)if(m&(1<<i)){
          const k=BigInt(labels[i]);v|=v<<k|v<<(k+1n);
        }cache.set(m,v);}
        return Boolean((cache.get(m)>>BigInt(n))&1n);
      };
      if(!gate.apply(first,rem,end,can))throw Error('physical prefix rejected '+b.mask);
      events++;
    }
    recovered++;
  }
  return {directions:recovered,events};
}
export function compareSupports(generator,seed=261841,tests=2700){
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/2**32*n);};
  let compatible=0,excluded=0;
  for(let trial=0;trial<tests;trial++){
    const n=3+rand(5),ks=Array.from({length:n},(_,i)=>n+1-i),mask=(1<<n)-1;
    const H=n+4+rand(12),first=rand(3),end=new Uint16Array(H+1),data=[];
    const width=4+rand(2*n+1);let left=width;
    for(let y=first;y<H;y++){if(left&&(!data.length||rand(4)===0)){const t=1+rand(left);end[y]=t;left-=t;}data.push(width-left);}
    end[H]=left;
    const reach=Array.from({length:mask+1},()=>new Set);
    for(let sub=0;sub<=mask;sub++){const set=reach[sub];set.add(0);for(let i=0;i<n;i++)if(sub&(1<<i)){
      for(const v of [...set]){set.add(v+ks[i]);set.add(v+ks[i]+1);}
    }}
    const ref=ks.every((k,i)=>[k,k+1].some(w=>{
      const h=2*k+1-w;for(let y=first;y+h<=H;y++){
        let ok=true;for(let t=first;t<H;t++){const c=y<=t&&t<y+h?w:0;
          if(!reach[mask^(1<<i)].has(data[t-first]-c)){ok=false;break;}
        }if(ok)return true;
      }return false;
    }));
    const out=generator(ks).apply(first,mask,end,(m,x)=>reach[m].has(x));
    if(ref!==out)throw Error('exhaustive start-domain mismatch '+trial);
    if(ref)compatible++;else excluded++;
  }
  return {compatible,excluded,tests};
}