// Exact GF(2) regression for relative coordinate-pivot selection.
const rank = cols => { let basis = [0,0,0], r = 0; for(let x of cols) { for(let i=2;i>=0;i--) if(x & (1<<i)) { if(basis[i]) x ^= basis[i]; else {basis[i]=x; r++; break;} } } return r; };
const pop = m => {let n=0; while(m){m&=m-1;n++;} return n;};
let matrices=0, protectedCases=0, localCases=0, strict=0, fail=0;
for(let code=0;code<4096;code++){
  const c=Array.from({length:4},(_,i)=>(code>>(3*i))&7);
  const ranks=Array.from({length:16},(_,m)=>rank(c.filter((_,i)=>m&(1<<i))));
  matrices++;
  const nullity=m=>pop(m)-ranks[m];
  for(let H=0;H<16;H++){
    protectedCases++;
    let B=H,P=0;
    for(let i=0;i<4;i++) if(!(H&(1<<i))){
      let t=B|(1<<i); if(ranks[t]>ranks[B]) B=t; else P|=1<<i;
    }
    if(pop(P)!==nullity(15)-nullity(H)||nullity(15^P)!==nullity(H)) fail++;
    for(let A=0;A<16;A++){
      localCases++; const d=nullity(A)-nullity(A&H),bound=pop(A&P);
      if(d>bound) fail++; if(d<bound) strict++;
    }
  }
}
console.log(JSON.stringify({matrices,protectedCases,localCases,strict,fail}));
if(fail) throw Error("relative pivot regression failed");
