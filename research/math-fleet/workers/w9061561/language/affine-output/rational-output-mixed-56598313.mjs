// node rational-output-mixed-56598313.mjs 3   (or 7, 9, or omit for all)
const p = 56598313, P = BigInt(p), modulus = P * P, scale = 1000000;
const cases = {3:{m:1,b:9,e:1},7:{m:7,b:7,e:6},9:{m:3,b:27,e:3}};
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
// If offset y has prefix cell h, every member (y+j)/m of the grid has a
// uniquely determined six-digit cell even if the offset is on the boundary.
function shiftedMasks(m, b, shifts, ordinary) {
  const good=new Uint8Array(scale);
  for(let cell=0;cell<scale;cell++) {
    let allowed=true;
    for(let j=0;j<m;j++) if(!ordinary[Math.floor((cell+scale*j)/m)]) {allowed=false;break;}
    good[cell]=Number(allowed);
  }
  const masks=new Uint32Array(b*scale), offsets=new Uint32Array(shifts.length);
  for(let r=0;r<b;r++) {
    for(let i=0;i<shifts.length;i++) offsets[i]=Math.floor((scale*shifts[i]+r)/b);
    for(let d=0;d<scale;d++) {
      let flags=0;
      for(let i=0;i<shifts.length;i++) {
        let cell=d+offsets[i]; if(cell>=scale) cell-=scale;
        if(good[cell]) flags|=1<<i;
      }
      masks[d*b+r]=flags;
    }
  }
  return masks;
}
function run(cofactor, ordinary) {
  const {m,b,e}=cases[cofactor];
  const shifts=Array.from({length:b},(_,i)=>i).filter(t=>gcd(t,b)===1);
  const masks=shiftedMasks(m,b,shifts,ordinary);
  check(shifts.length<31 && scale*b*p<2**52 && p*p<2**52,"integer arithmetic bounds");
  const samples=96, low=[], top=[], tiny=[], firstRejection=Array(samples).fill(0);
  let controls=0;
  for(let i=0;i<samples;i++) {
    const k=10*i+17; // A different deterministic sample sequence from the first replay.
    const h=power(BigInt(k),P*BigInt(e),modulus);
    check(power(h,(P-1n)/BigInt(e),modulus)===1n,"restricted Teichmuller subgroup");
    low[i]=Number(h%P); top[i]=Number(h/P); tiny[i]=Math.floor(scale*b*low[i]/p);
    for(const A of [0,1,117,Math.floor(p/2),p-1]) {
      const y=(top[i]+A*low[i])%p;
      const F=Math.floor((scale*b*y+tiny[i])/p);
      const exact=((1n+P*BigInt(A))*h)%modulus;
      const expected=Number(BigInt(scale*b)*exact/modulus);
      check(F===expected,"two-limb value"); controls++;
      for(const t of shifts) {
        const digit=Math.floor((F+scale*t)/b)%scale;
        const sum=(BigInt(b)*exact+BigInt(t)*modulus)%(BigInt(b)*modulus);
        check(digit===Number(BigInt(scale)*sum/(BigInt(b)*modulus)),"shifted digit"); controls++;
      }
    }
  }
  const all=(1<<shifts.length)-1;
  for(let A=0;A<p;A++) {
    let flags=all;
    for(let i=0;i<samples && flags;i++) {
      const y=(top[i]+A*low[i])%p;
      const F=Math.floor((scale*b*y+tiny[i])/p);
      flags &= masks[F];
      if(!flags) firstRejection[i]++;
    }
    check(!flags,"a label retained a possible shift");
  }
  return {cofactor,m,b,e,shifts,cosetLabels:p,exactDigitControls:controls,
    lastSample:firstRejection.findLastIndex(n=>n>0)+1,firstRejection};
}
const ordinary=ordinaryWords();
const requested=process.argv[2] ? [Number(process.argv[2])]:[3,7,9];
for(const c of requested) check(Object.hasOwn(cases,c),"expected cofactor 3, 7 or 9");
console.log(JSON.stringify(requested.map(c=>run(c,ordinary)),null,2));
