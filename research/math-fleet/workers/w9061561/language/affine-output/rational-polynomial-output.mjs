// node rational-polynomial-output.mjs denominator a0 ... adeg
// The index polynomial is (a0+...+adeg*X^deg)/denominator.
const absolute = value => value < 0n ? -value : value;
function gcd(a,b) {
  a=absolute(a); b=absolute(b);
  while (b) [a,b]=[b,a%b];
  return a;
}
function makeTarget(index,d) {
  if (d<=0n || index.length<2 || index[index.length-1]===0n) throw Error("positive denominator and nonconstant index are required");
  let denominator=2n*d*d;
  const q=Array(2*index.length-1).fill(0n);
  for (let i=0;i<index.length;i++) {
    q[i]+=d*index[i];
    for (let j=0;j<index.length;j++) q[i+j]+=index[i]*index[j];
  }
  const common=q.reduce((a,b)=>gcd(a,b),denominator);
  return {numerator:q.map(z=>z/common),denominator:denominator/common};
}
function stableBlocks(coefficients) {
  let borrow=0n,largest=0;
  const blocks=[];
  for (const coefficient of coefficients.slice(0,-1)) {
    const value=coefficient-borrow;
    borrow=value<0n ? 1n : 0n;
    const digits=String(value<0n ? -value-1n : value);
    const fixed=value<0n ? Array.from(digits,c=>String(9-Number(c))).join('') : digits;
    blocks.push({padding:value<0n ? 9 : 0,fixed});
    largest=Math.max(largest,fixed.length);
  }
  const head=coefficients[coefficients.length-1]-borrow;
  if (head<0n) throw Error("eventually negative numerator");
  return {head:head===0n ? "" : String(head),blocks:blocks.reverse(),threshold:BigInt(largest+1)};
}
function classifier(index,d) {
  const {numerator,denominator}=makeTarget(index,d);
  const {head,blocks,threshold}=stableBlocks(numerator);
  const transitions=Array.from({length:32},(_,mask)=>{
    let fullMask=mask;
    for(let i=0;i<5;i++) if (mask&(1<<i)) fullMask|=1<<(9-i);
    return Array.from({length:10},(_,gap)=>((fullMask<<gap)|(fullMask>>gap))&31);
  });
  const advance=(state,digit)=>{
    const residue=state>>5n, mask=Number(state&31n), divided=10n*residue+BigInt(digit);
    return 32n*(divided%denominator)+BigInt(transitions[mask][Number(divided/denominator)]);
  };
  const fixed=(state,word)=>{
    for (const digit of word) state=advance(state,Number(digit));
    return state;
  };
  const start=fixed(31n,head);
  const accepted=state=>(state>>5n)===0n && (state&31n)!==0n;
  const cache=new Map();
  function repeat(state,digit,count) {
    if (count===0n) return state;
    const key=state*10n+BigInt(digit);
    let orbit=cache.get(key);
    if (!orbit) {
      const states=[],position=new Map(); let s=state;
      while (!position.has(s)) {
        position.set(s,states.length); states.push(s); s=advance(s,digit);
      }
      const split=position.get(s);
      orbit={states,split,period:states.length-split};
      cache.set(key,orbit);
    }
    if (count<BigInt(orbit.states.length)) return orbit.states[Number(count)];
    return orbit.states[orbit.split+Number((count-BigInt(orbit.split))%BigInt(orbit.period))];
  }
  function acceptsStable(k) {
    let state=start;
    for (const block of blocks) {
      state=repeat(state,block.padding,k-BigInt(block.fixed.length));
      state=fixed(state,block.fixed);
    }
    return accepted(state);
  }
  const isolated=[],progressions=[];
  for (let k=0n;k<threshold;k++) {
    const X=10n**k;
    const value=numerator.reduceRight((a,b)=>a*X+b,0n);
    if (value>=0n && accepted(fixed(31n,String(value)))) isolated.push(k);
  }
  // On each progression the current state before the next variable gap is fixed.
  function descend(stage,state,first,step) {
    if (!(state&31n)) return;
    if (stage===blocks.length) {
      if (accepted(state)) progressions.push({first,step});
      return;
    }
    const block=blocks[stage], position=new Map(), orbit=[];
    let current=repeat(state,block.padding,first-BigInt(block.fixed.length));
    while (!position.has(current)) {
      position.set(current,orbit.length); orbit.push(current);
      current=repeat(current,block.padding,step);
    }
    const split=position.get(current), length=orbit.length-split;
    for (let t=0;t<split;t++) {
      const k=first+step*BigInt(t);
      if (acceptsStable(k)) isolated.push(k);
    }
    for (let t=split;t<orbit.length;t++) {
      descend(stage+1,fixed(orbit[t],block.fixed),
        first+step*BigInt(t),step*BigInt(length));
    }
  }
  descend(0,start,threshold,1n);
  isolated.sort((a,b)=>a<b?-1:a>b?1:0);
  progressions.sort((a,b)=>a.first<b.first?-1:a.first>b.first?1:0);
  return {indexNumerator:index.map(String),indexDenominator:String(d),
    targetDenominator:String(denominator),isolatedExponents:isolated.map(String),
    progressions:progressions.map(o=>({first:String(o.first),step:String(o.step)}))};
}
function selfTest() {
  let checks=0;
  function allowed(word) {
    let reachable=new Set([0,1,2,3,4,5,6,7,8,9]);
    for (const char of word) {
      const next=new Set(), gap=Number(char);
      for (const a of reachable) for (let b=0;b<10;b++) if (Math.abs(b-a)===gap) next.add(b);
      reachable=next;
    }
    return reachable.size>0;
  }
  const examples=[];
  for (let d=1;d<=5;d++) for (let a=1;a<=2;a++) for (let c=-2;c<=2;c++) {
    for (const polynomial of [[c,a],[c,-1,a],[c,2,a]]) examples.push([BigInt(d),polynomial.map(BigInt)]);
  }
  examples.push([11n,[-2n,2n]],[11n,[5n,1n]],[33n,[2n,3n]],[22n,[-2n,2n]]);
  for (const [d,coefficients] of examples) {
    const result=classifier(coefficients,d);
    const keys=new Set(result.isolatedExponents);
    const periodic=result.progressions.map(p=>[BigInt(p.first),BigInt(p.step)]);
    const through=d===11n ? 300n : 45n;
    let X=1n;
    for (let k=0n;k<=through;k++,X*=10n) {
      const p=coefficients.reduceRight((a,b)=>a*X+b,0n);
      const n=p/d;
      const expected=p%d===0n && allowed(String(n*(n+1n)/2n));
      const actual=keys.has(String(k)) || periodic.some(([first,step])=>k>=first&&(k-first)%step===0n);
      if (expected!==actual) throw Error("direct-test mismatch at "+[d,coefficients,k].join("/"));
      checks++;
    }
  }
  return {polynomials:examples.length,checks};
}
const args=process.argv.slice(2);
if (args.length===1 && args[0]==="--self-test") console.log(JSON.stringify(selfTest()));
else {
  if (args.length<3 || !args.every(x=>/^-?\d+$/.test(x))) throw Error("provide denominator and coefficients in ascending order");
  console.log(JSON.stringify(classifier(args.slice(1).map(BigInt),BigInt(args[0]))));
}
