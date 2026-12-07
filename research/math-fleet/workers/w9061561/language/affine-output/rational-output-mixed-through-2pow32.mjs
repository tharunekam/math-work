// node rational-output-mixed-through-2pow32.mjs [11|13|21|31|33|39]
const p = 56598313, P = BigInt(p), modulus = P * P, scale = 1000000;
const cases={11:[11,11,2],13:[13,13,6],21:[7,63,6],31:[1,961,465],33:[11,99,2],39:[13,117,6]};
function gcd(a,b) { while(b) [a,b]=[b,a%b]; return a; }
function check(ok, reason) { if (!ok) throw new Error(reason); }
function power(base, exponent, mod) {
  let result=1n;
  while(exponent>0n) {
    if(exponent&1n) result=result*base%mod;
    base=base*base%mod;
    exponent>>=1n;
  }
  return result;
}
// Mark all six-digit words by traversing the ten million seven-digit input
// strings (including a zero first input digit for internal substrings).
function ordinaryWords() {
  const ordinary=new Uint8Array(scale);
  function visit(last, length, code) {
    if(length===6) { ordinary[code]=1; return; }
    for(let next=0;next<10;next++) visit(next,length+1,10*code+Math.abs(next-last));
  }
  for(let last=0;last<10;last++) visit(last,0,0);
  let count=0;for(const possible of ordinary) count+=possible;
  check(count===741255,"six-digit ordinary language");
  return ordinary;
}

function offsetWords(m,ordinary) {
  const good=new Uint8Array(scale);
  for (let d=0;d<scale;d++) {
    let valid=true;
    for (let j=0;j<m;j++) if(!ordinary[Math.floor((d+scale*j)/m)]) {valid=false;break;}
    good[d]=Number(valid);
  }
  // For x and t/b, the first cell of x+t/b is one of the two adjacent
  // cells obtained from the first cell of x. Keeping either is necessary.
  const relaxed=new Uint8Array(2*scale);
  for (let d=0;d<scale;d++) relaxed[d]=relaxed[d+scale]=good[d]|good[(d+1)%scale];
  return relaxed;
}
function shiftGroups(b) {
  const step=Number(power(10n,P-1n,BigInt(b)));
  const found=new Uint8Array(b), groups=[];
  for(let i=1;i<b;i++) {
    if(found[i] || gcd(i,b)!==1) continue;
    let t=i, group=[];
    do {
      check(!found[t],"disjoint shift cycles");
      found[t]=1; group.push(t); t=t*step%b;
    } while(t!==i);
    groups.push(group);
  }
  return groups;
}
function makeMaskTable(groups,relaxed,b) {
  const stride=Math.ceil(groups.length/32), mask=new Uint32Array(scale*stride);
  for(let j=0;j<groups.length;j++) {
    const shifts=groups[j].map(t=>Math.floor(scale*t/b));
    const bit=1<<(j%32), chunk=Math.floor(j/32);
    for(let d=0;d<scale;d++){
      let valid=true;
      for(const off of shifts) if(!relaxed[d+off]) { valid=false;break; }
      if(valid) mask[d*stride+chunk]|=bit;
    }
  }
  return {stride,mask};
}
function run(c,ordinary) {
  const [m,b,e]=cases[c], groups=shiftGroups(b);
  check(Number(power(10n,BigInt(e),BigInt(b)))===1,"secondary order");
  const relaxed=offsetWords(m,ordinary),{stride,mask}=makeMaskTable(groups,relaxed,b);
  const samples=110,low=[],high=[],tiny=[],out=Array(samples).fill(0),flags=new Uint32Array(stride);
  let controls=0;
  for(let i=0;i<samples;i++) {
    const k=17+10*i;
    const h=power(BigInt(k),P*BigInt(e),modulus);
    low[i]=Number(h%P);high[i]=Number(h/P);tiny[i]=Math.floor(scale*low[i]/p);
    for(const A of [0,1,2137,Math.floor(p/2),p-1]) {
      const exact=(h*(1n+P*BigInt(A)))%modulus;
      const d=Math.floor((scale*((high[i]+low[i]*A)%p)+tiny[i])/p);
      check(d===Number(BigInt(scale)*exact/modulus),"p-component digit");controls++;
      for(const group of groups) for(const t of group) {
        const th=BigInt(b)*exact+BigInt(t)*modulus;
        const cell=Number(BigInt(scale)*(th%(BigInt(b)*modulus))/(BigInt(b)*modulus));
        const first=(d+Math.floor(scale*t/b))%scale;
        check(cell===first||cell===(first+1)%scale,"two-cell relaxation");controls++;
      }
    }
  }
  let survivors=0;
  for(let A=0;A<p;A++) {
    flags.fill(0xffffffff);
    let alive=true;
    for(let i=0;i<samples && alive;i++) {
      const Y=(high[i]+A*low[i])%p;
      const d=Math.floor((scale*Y+tiny[i])/p);
      let remains=0,off=d*stride;
      for(let j=0;j<stride;j++) {flags[j]&=mask[off+j];remains|=flags[j];}
      if(!remains) {alive=false;out[i]++;}
    }
    if(alive)survivors++;
  }
  return {c,m,b,e,shiftCount:groups.reduce((z,s)=>z+s.length,0),shiftGroups:groups.length,
    maxGroup:Math.max(...groups.map(s=>s.length)),addresses:p,controls,survivors,
    lastSample:out.findLastIndex(n=>n>0)+1,firstRejection:out};
}
const ordinary=ordinaryWords();
const selected=process.argv[2] ? [Number(process.argv[2])] : Object.keys(cases).map(Number);
for(const c of selected)check(Object.hasOwn(cases,c),"unexpected cofactor");
const checked=selected.map(c=>run(c,ordinary));
if(checked.some(row=>row.survivors!==0))throw new Error("a unit shift survived");
console.log(JSON.stringify(checked,null,2));
