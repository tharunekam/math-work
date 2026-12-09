function prepare(events) {
  const W=64,P=2**26,B=8,states=64,patterns=3**B
  const transfer=new Uint32Array(states*patterns)
  for(let pattern=0;pattern<patterns;pattern++) for(let init=0;init<states;init++) {
    let x=init,g=pattern,out=0,pow=1
    for(let k=0;k<B;k++) {
      const digit=g%3
      const top=x>>>4
      out+=Math.min(2,top)*pow
      x=(x^((x<<1)|(x<<2)|(digit===2?3:digit)))&63
      pow*=3;g=(g/3)|0
    }
    transfer[(pattern<<6)|init]=(out<<6)|x
  }
  const flow=new Uint16Array(P/B),wanted=new Set(events.map(t=>((t-t%B)%P)/B)),low=new Map()
  let a=1,b=0
  for(let block=0;block<flow.length;block++) {
    if(wanted.has(block)) low.set(block,[a>>>0,b>>>0])
    let pat=0,pow=1
    for(let k=0;k<B;k++) {
      pat+=Math.min(2,b>>>30)*pow;pow*=3
      const v=b^((b<<1)|(b<<2)|(a>>>31)|(a>>>30))
      a^=(a<<1)|(a<<2);b=v
    }
    flow[block]=pat
  }
  if(a!==1||b!==0)throw Error('64-site prefix failed its expected period')
  return {flow,transfer,low}
}
function advance(env,ss,start,finish) {
  const {transfer,flow}=env,mask=flow.length-1;
  let [a,b,c,d]=ss
  for(let t=start/8;t<finish/8;t++) {
    let v=transfer[(flow[t&mask]<<6)|a];a=v&63
    v=transfer[(v&~63)|b];b=v&63
    v=transfer[(v&~63)|c];c=v&63
    v=transfer[(v&~63)|d];d=v&63
  }
  return [a,b,c,d]
}
function at(env,x,aligned,t) {
  const [lo,hi]=env.low.get((aligned/8)%(2**23))
  let s=BigInt(lo)|(BigInt(hi)<<32n)
  for(let i=0;i<x.length;i++)s|=BigInt(x[i])<<BigInt(64+6*i)
  for(let n=aligned;n<t;n++)s^=(s<<1n)|(s<<2n)
  return s&((1n<<88n)-1n)
}
function frontTests(s) {
 let zeros=0
 for(let i=0;i<43;i++) {
   if((s>>BigInt(2*i+1))&1n)break
   zeros++; s^=(s<<1n)|(s<<2n)
 }
 return zeros
}

const oldPhases=[0,4,1870659584,7505707012,10737418240,12608077824,12817793028,13035896832,13463715844,13948157956,15032385540]
const basePeriod=2**34
function eventList(end) {
  const entries=new Set([0])
  for (let r=21;r<=end;r++) entries.add(2**r)
  for (let offset=0;offset<2**end;offset+=basePeriod)
    for (const residue of oldPhases) entries.add(offset+residue)
  return [...entries].sort((a,b)=>a-b)
}
function observe(s,t) {
  let diff=s^1n,first=0
  while(diff!==0n && !(diff&1n)) {first++;diff>>=1n}
  return {time:t,frontHex:s.toString(16),firstDifferent:diff?first:null,whiteTests:frontTests(s)}
}
function ranked(events,r) {
  const p=2**r,bound=events.find(x=>x.time===p)
  if(!bound || bound.firstDifferent===null)throw Error('record exceeds the represented front')
  const tests=Math.floor(bound.firstDifferent/2)
  if(tests>43)throw Error('insufficient odd-site test count')
  const residues=events.filter(e=>e.time<p && oldPhases.includes(e.time%basePeriod) && e.whiteTests>=tests).map(e=>e.time)
  if(r===34 && JSON.stringify(residues)!==JSON.stringify(oldPhases))throw Error('old phase replay mismatch')
  const S=new Set(residues),triples=[]
  for(const a of residues) for(const b of residues) if(a!==b && S.has((2*b-a+p)%p))triples.push([a,b,(2*b-a+p)%p])
  return {rank:r,firstDifferent:bound.firstDifferent,oddTests:tests,residues,threeTermProgressions:triples}
}
function replay(end) {
  if(!Number.isInteger(end)||end<34||end>37) throw Error('rank must be 34 through 37')
  const times=eventList(end),env=prepare(times),samples=[],results=[]
  let state=[0,0,0,0],time=0
  for(const t of times) {
    const rounded=t-t%8
    state=advance(env,state,time,rounded);time=rounded
    samples.push(observe(at(env,state,rounded,t),t))
    if(t>=basePeriod && Number.isInteger(Math.log2(t))) {
      const row=ranked(samples,Math.log2(t))
      results.push(row)
      if(typeof process!=='undefined') console.error('verified rank',row.rank,'with',row.residues.length,'eligible half phases')
    }
  }
  return {results,samples}
}
if(typeof module!=='undefined' && require.main===module) console.log(JSON.stringify(replay(Number(process.argv[2]||37)),null,2))
