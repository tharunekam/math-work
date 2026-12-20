'use strict'
// Reverse-time two-track evolution. A half-size m uses temporal phase -m.
const residues34=[0,4,1870659584,7505707012,10737418240,12608077824,12817793028,13035896832,13463715844,13948157956,15032385540]
const period34=2**34
function timesThrough(rank) {
  const times=new Set([0])
  for(let r=21;r<=rank;r++)times.add(2**r)
  for(let t=0;t<2**rank;t+=period34)
    for(const m of residues34)times.add(t+(period34-m)%period34)
  return [...times].sort((a,b)=>a-b)
}
function build(times) {
  // Each table entry advances FOUR pairs over EIGHT western symbols and
  // emits the old easternmost pair's eight symbols for the next block.
  const table=new Uint32Array((3**8)*256)
  for(let pat=0;pat<3**8;pat++) for(let st=0;st<256;st++) {
    let a=st&15,b=st>>>4, west=pat, out=0,mul=1
    for(let k=0;k<8;k++) {
      out+=mul*((b&8)?2:((a&8)?1:0))
      const q=west%3
      a=(a^(((a|b)<<1)|Number(q!==0)))&15
      b=(b^(a|(b<<1)|Number(q===2)))&15
      west=(west/3)|0;mul*=3
    }
    table[pat*256+st]=out*256+a+16*b
  }
  const n=2**22,clock=new Uint16Array(n),aim=new Set(times.map(t=>Math.floor(t/8)%n)),lower=new Map()
  let a=0,b=1
  for(let i=0;i<n;i++) {
    if(aim.has(i))lower.set(i,[a>>>0,b>>>0])
    let digits=0,mul=1
    for(let k=0;k<8;k++) {
      digits+=mul*((b>>>31)?2:(a>>>31));mul*=3
      a^=(a|b)<<1;b^=a|(b<<1)
    }
    clock[i]=digits
  }
  if(a!==0 || b!==1)throw Error('western 32-pair period mismatch')
  return {table,clock,lower}
}
function walk(env,state,from,to) {
  const {clock,table}=env,n=clock.length-1
  let [s0,s1,s2]=state
  for(let i=from/8;i<to/8;i++) {
    let val=table[clock[i&n]*256+s0];s0=val&255
    val=table[(val&~255)+s1];s1=val&255
    val=table[(val&~255)+s2];s2=val&255
  }
  return [s0,s1,s2]
}
function sample(env,state,from,t) {
  const init=env.lower.get(from/8%env.clock.length)
  let a=BigInt(init[0]),b=BigInt(init[1])
  for(let i=0;i<3;i++){
    a|=BigInt(state[i]&15)<<BigInt(32+4*i)
    b|=BigInt(state[i]>>>4)<<BigInt(32+4*i)
  }
  for(let n=from;n<t;n++) {a^=(a|b)<<1n;b^=a|(b<<1n)}
  const mask=(1n<<44n)-1n
  a&=mask;b&=mask
  function low(x){let c=0;while(c<44 && !(x&1n)){c++;x>>=1n}return c}
  return {time:t,a:a.toString(16),b:b.toString(16),white:low(a),returnWidth:low(a|((b^1n)<<1n))}
}
function screen(samples,r) {
  const p=2**r, atReturn=samples.find(x=>x.time===p), width=atReturn.returnWidth
  if(width===44) {
    // The stored A indices are 0..43. The other disjunct at index 44
    // is B_43, which is still represented. Its one is an exact witness.
    if(!(BigInt('0x'+atReturn.b)&(1n<<43n)))throw Error('return escapes the 44-pair representation');
  } else if(width>44)throw Error('malformed truncated width')
  const values=[]
  for(const z of samples) {
    if(z.time>=p||z.white<width)continue
    const m=(p-z.time)%p
    if(residues34.includes(m%period34)) values.push(m)
  }
  values.sort((a,b)=>a-b)
  if(r===34 && JSON.stringify(values)!==JSON.stringify(residues34)) throw Error('base mismatch')
  return {rank:r,width,residues:values}
}
function replay(rank) {
  if(!Number.isInteger(rank)||rank<34||rank>37)throw Error('rank must be 34 through 37')
  const times=timesThrough(rank),env=build(times),samples=[],results=[]
  let state=[0,0,0],time=0
  for(const t of times) {
    const stop=t-t%8
    state=walk(env,state,time,stop);time=stop
    samples.push(sample(env,state,stop,t))
    if(t>=period34 && Number.isInteger(Math.log2(t)))results.push(screen(samples,Math.log2(t)))
  }
  return {results,samples}
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(replay(Number(process.argv[2]||37)),null,2))
