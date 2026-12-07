import {population32,forbidden,reflect45} from '../frontier.mjs';

export function cap23(){
  const cap=new Uint8Array(1<<23);
  for(let m=1;m<cap.length;m++){
    let free=true;
    for(let d=1;d<=7;d++)if(m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d))){free=false;break;}
    if(free)cap[m]=population32(m);
  }
  for(let b=1;b<cap.length;b*=2)for(let start=0;start<cap.length;start+=2*b)
    for(let j=0;j<b;j++)if(cap[start+j]>cap[start+b+j])cap[start+b+j]=cap[start+j];
  return cap;
}

function band(w0,w1,w2,p){
  if(p<0)return p<=-32?0:w0<<(-p);
  let a,b;
  if(p<32){a=w0;b=w1;}else if(p<64){a=w1;b=w2;p-=32;}
  else if(p<96){a=w2;b=0;p-=64;}else return 0;
  return p?(a>>>p)|(b<<(32-p)):a;
}

// S contains the occupied sites at positions 45 through 66. A prospective
// site survives precisely when inserting it into the entire held board leaves it free.
export function availAfterInsertion(left,S){
  const w0=left|0,w1=Math.floor(left/2**32)|(S<<13),w2=S>>>19;
  let noNear=0,noFar=0;
  for(let d=1;d<=29;d++){
    const a=band(w0,w1,w2,45-d),b=band(w0,w1,w2,45-2*d),c=band(w0,w1,w2,45-3*d);
    const x=band(w0,w1,w2,45+d),y=band(w0,w1,w2,45+2*d),z=band(w0,w1,w2,45+3*d);
    noNear|=(a&b&c)|(a&b&x)|(a&x&y)|(x&y&z);
    noFar|=band(w0,w1,w2,67-d)&band(w0,w1,w2,67-2*d)&band(w0,w1,w2,67-3*d);
  }
  const n=((1<<22)-1)&~noNear,f=((1<<23)-1)&~noFar;
  if((n&S)!==S)throw Error('positive seed has a progression');
  return [n,f];
}

export function prepareMixed(fp){
  const possible=[],rules=[],ids=new Uint16Array(1<<22);
  for(let i=0;i<22;i++)for(let j=i+1;j<22;j++){
    const d=j-i,a=45+i-2*d,b=a+d;
    if(a>=0&&b<45)possible.push([(1<<i)|(1<<j),(a<32?1<<a:0)|(b<32?1<<b:0),
      (a>=32?1<<(a-32):0)|(b>=32?1<<(b-32):0)]);
  }
  for(const [id,[m]] of fp.yes.entries()){
    const pairs=possible.filter(([n])=>(n&m)===n);
    rules.push({m,ban:forbidden(reflect45(m)),lo:Int32Array.from(pairs,x=>x[1]),hi:Int32Array.from(pairs,x=>x[2])});
    ids[m]=id+1;
  }
  return {accepts:fp.accepts,ids,rules};
}
export function scanMixed(bytes,part,fp,cap,from=part.first,to=part.stop,router=null,selectedOrdinals=null){
  const cache=new Map(),hist=new Uint32Array(fp.rules.length),firstBounds=Array(46).fill(0);
  const nearBitmap=new Uint8Array(Math.ceil((to-from)/8)),survivorBitmap=nearBitmap.slice();
  let prior=part.prior,gap=0,power=1,ordinal=part.first,total=0,forward=0,reverse=0,balanced=0,
      prefix=0,incidences=0,comparisons=0,oneSplit=0,twoSplit=0,survivors=0;
  for(const byte of bytes){
    gap+=(byte&127)*power;
    if(byte&128){power*=128;continue;}
    if(!gap)throw Error('invalid left census gap');
    prior+=gap;gap=0;power=1;
    const ord=ordinal++;if(ord<from)continue;if(ord>=to)break;
    total++;
    if(selectedOrdinals && !(selectedOrdinals[(ord-from)>>3]&(1<<((ord-from)&7))))continue;
    const av=((1<<22)-1)^forbidden(prior);
    let ids=cache.get(av);
    if(ids===undefined){
      ids=[];
      if(fp.accepts(av)){
        for(let sub=av;sub;sub=(sub-1)&av)if(fp.ids[sub])ids.push(fp.ids[sub]-1);
        if(!ids.length)throw Error('empty positive antichain');
      }
      cache.set(av,ids);
    }
    if(!ids.length)continue;
    forward++;const lo=prior|0,hi=Math.floor(prior/2**32),front=reflect45(prior)%2**22;
    let someRev=false,someBal=false,somePrefix=false,someSurvive=false;
    for(const id of ids){
      comparisons++;const row=fp.rules[id],rev=!(front&row.ban);
      let bal=true;for(let j=0;j<row.lo.length;j++)if((lo&row.lo[j])===row.lo[j]&&(hi&row.hi[j])===row.hi[j]){bal=false;break;}
      someRev||=rev;someBal||=bal;
      if(!rev||!bal)continue;
      somePrefix=true;incidences++;hist[id]++;
      const [n,f]=availAfterInsertion(prior,row.m);
      const x=cap[n]+cap[f],y=cap[n+(f%2)*2**22]+cap[f>>>1];
      firstBounds[x]++;if(x>=20)oneSplit++;if(x>=20&&y>=20){twoSplit++;someSurvive=true;if(router)router.visit(prior,row.m,n,f);}
    }
    reverse+=someRev;balanced+=someBal;prefix+=somePrefix;survivors+=someSurvive;
    if(somePrefix)nearBitmap[(ord-from)>>3]|=1<<((ord-from)&7);
    if(someSurvive)survivorBitmap[(ord-from)>>3]|=1<<((ord-from)&7);
  }
  if(total!==to-from)throw Error('missing left rows');
  return {hist,nearBitmap,survivorBitmap,counts:{from,to,total,forward,reverse,balanced,prefix,incidences,comparisons,
    one_split_incidences:oneSplit,two_split_incidences:twoSplit,surviving_left:survivors,first_bound_histogram:firstBounds}};
}

export function tailRouter(cap,observer={}){
  if(cap[(1<<22)-1]>=20)throw Error("near-only bound");
  let old=-1,seen=new Set(),leftTouched=0;
  const counts={positive_seeds:0,additional_near_subsets:0,distinct_prefixes_tested:0,free_prefixes:0,
    final_capacity_passes:0,tail_subsets:0,free_tail_candidates:0,physically_free_right:0,opposed:0,free_boards:0};
  const physical=[];
  function firstWindow(word,width){
    for(let d=1n;3n*d<BigInt(width);d++){const starts=word&(word>>d)&(word>>(2n*d))&(word>>(3n*d));
      if(starts)return [(starts&-starts).toString(2).length-1,Number(d)];}
    return null;
  }
  function visit(left,mandatory,n,f){
    counts.positive_seeds++;if(left!==old){old=left;seen=new Set();leftTouched++;}
    const extra=n^mandatory,farLimit=cap[f];
    for(let x=extra;;x=(x-1)&extra){
      const t=mandatory|x,k=20-population32(t);counts.additional_near_subsets++;
      if(k>0&&k<=farLimit&&!seen.has(t)){
        seen.add(t);counts.distinct_prefixes_tested++;
        const prefix=BigInt(left)|(BigInt(t)<<45n);
        if(!firstWindow(prefix,67)){
          counts.free_prefixes++;
          const [,ff]=availAfterInsertion(left,t);
          if(cap[ff]>=k){
            counts.final_capacity_passes++;
            observer.frontier?.(left,t,ff,k);
            function supply(available,chosen,need){
              if(need){
                while(population32(available)>=need){const b=available&-available;available^=b;supply(available,chosen|b,need-1);}return;
              }
              counts.tail_subsets++;if(cap[chosen]!==k)return;
              counts.free_tail_candidates++;
              const right=t+chosen*2**22;
              if(firstWindow(BigInt(right),45))return;
              counts.physically_free_right++;
              const inward=reflect45(right),leftFront=reflect45(left)%2**22;
              observer.right?.(left,inward);
              if(forbidden(inward)&leftFront)return;
              counts.opposed++;
              const hit=firstWindow(prefix|(BigInt(chosen)<<67n),90);
              if(!hit){counts.free_boards++;throw Error('free balanced 41-point board');}
              physical.push([left,inward,...hit]);
            }
            supply(ff,0,k);
          }
        }
      }
      if(!x)break;
    }
  }
  return {visit,counts,physical,numberOfLeftWords:()=>leftTouched};
}
