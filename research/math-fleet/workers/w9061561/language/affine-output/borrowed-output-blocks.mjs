// Run with Node: node borrowed-output-blocks.mjs
// Coefficients are supplied in ascending degree. All evaluations are exact.
function assertEqual(a,b,label) {
  if (a!==b) throw new Error(label+": "+String(a)+" != "+String(b));
}
function pow10(n) { return 10n**BigInt(n); }
function evaluate(coefficients,x) {
  return coefficients.reduceRight((sum,value)=>sum*x+value,0n);
}
function paths(word,start) {
  let list = [{digit:start, word:""}];
  for (const symbol of word) {
    const delta=Number(symbol), next=[];
    for (const entry of list) {
      for (const digit of new Set([entry.digit-delta,entry.digit+delta])) {
        if (0<=digit && digit<=9) next.push({digit,word:entry.word+digit});
      }
    }
    list=next;
  }
  return list;
}
function transform(n) {
  const s=String(n);
  let answer=0n;
  for(let i=1;i<s.length;i++) answer=10n*answer+BigInt(Math.abs(Number(s[i])-Number(s[i-1])));
  return answer;
}
function normalize(raw) {
  const d=raw.length-1, blocks=[];
  let borrow=0n;
  for(let i=0;i<d;i++){
    const r=BigInt(raw[i])*pow10(i)-borrow;
    borrow=r<0n?1n:0n;
    const width=String(r<0n?-r:r).length;
    const word=borrow?String(pow10(width)+r).padStart(width,"0"):String(r);
    blocks.push({nine:r<0n,width,word});
  }
  const high=String(BigInt(raw[d])*pow10(d)-borrow);
  return {high,blocks};
}
// Returns 11*72 times the periodic tail as an integer.
function scaledTail(digit,nine) {
  if (!nine) return 88n*BigInt(digit);
  return digit===0?720n:72n;
}
function check(raw,K,details) {
  const d=raw.length-1,X=pow10(K),{high,blocks}=normalize(raw);
  const target=evaluate(raw.map(BigInt),10n*X);
  const genuine=String(target);
  let expanded=high;
  for(let i=d-1;i>=0;i--) {
    const b=blocks[i];
    expanded+=(b.nine?"9":"0").repeat(K-b.width)+b.word;
  }
  assertEqual(expanded,genuine,"forward blocks");
  const direct=new Set(), modeled=new Set();
  const zeroBasedFirst=blocks.map(b=>b.nine).lastIndexOf(true);
  if(zeroBasedFirst<0) throw new Error("no borrowed block");
  function descend(i,digit,tail,coefficients,c,A) {
    if(i<0) {
      details.paths++;
      if(zeroBasedFirst===d-1) details.topBorrowPaths++;
      if(blocks[0].nine) details.bottomBorrowPaths++;
      if(blocks.some(b=>b.nine&&b.word.startsWith("0"))) details.paddedComplements++;
      const coeff=coefficients.slice();
      coeff[0]+=99n;
      if(coeff[zeroBasedFirst+1]%11n===0n) throw new Error("missing 11-adic obstruction");
      assertEqual((coeff[0]-99n)%8n,0n,"constant is 1 mod 8 in the 2-adic integers");
      modeled.add(String(c)+tail);
      for(const h of [1,2,4]) {
        const m=BigInt(String(c).repeat(h)+tail);
        assertEqual(transform(m),target,"direct difference");
        assertEqual(11n*A*pow10(h)*X**BigInt(d)+evaluate(coeff,X),99n*(8n*m+1n),"radicand");
        details.radicands++;
      }
      return;
    }
    const block=blocks[i],gap=K-block.width;
    if(block.nine && digit!==0 && digit!==9) return;
    const word=block.nine?(digit===0?"90":"09").repeat(Math.ceil(gap/2)).slice(0,gap):String(digit).repeat(gap);
    const shifted=Number(word[word.length-1]);
    const headTail=scaledTail(digit,block.nine),endTail=scaledTail(shifted,block.nine);
    for(const out of paths(block.word,shifted)) {
      const next=coefficients.slice();
      next[i+1]+=headTail;
      next[i]+=792n*BigInt(out.word)-endTail*pow10(block.width);
      descend(i-1,out.digit,tail+word+out.word,next,c,A);
    }
  }
  for(let c=1;c<=9;c++){
    for(const out of paths(genuine,c)) direct.add(String(c)+out.word);
    for(const head of paths(high,c)){
      const A=8n*BigInt(c)*pow10(high.length);
      const coeff=Array(d+1).fill(0n);
      coeff[d]=792n*BigInt(head.word)-11n*A;
      descend(d-1,head.digit,head.word,coeff,c,A);
    }
  }
  assertEqual(direct.size,modeled.size,"inverse path counts");
  for(const input of direct) if(!modeled.has(input)) throw new Error("missing inverse word");
  if(direct.size===0) details.empty++;
}
const polynomials=[];
function addDegree(d,tail=[]) {
  if(tail.length===d) {
    if(tail.some(a=>a<0)) polynomials.push([...tail,1]);
    return;
  }
  for(const a of [-1,0,1]) addDegree(d,[...tail,a]);
}
for(let degree=1;degree<=4;degree++) addDegree(degree);
polynomials.push([-9,1], [-11,0,1], [7,0,-2,0,1], [9,-99,11,1], [0,3,-91,2]);
const details={polynomials:polynomials.length,configurations:0,paths:0,radicands:0,empty:0,
  topBorrowPaths:0,bottomBorrowPaths:0,paddedComplements:0};
for(const poly of polynomials) {
  const maxWidth=Math.max(...normalize(poly).blocks.map(b=>b.width));
  for(const K of [maxWidth+1,maxWidth+2]) {
    check(poly,K,details);
    details.configurations++;
  }
}
console.log(JSON.stringify(details,null,2));
