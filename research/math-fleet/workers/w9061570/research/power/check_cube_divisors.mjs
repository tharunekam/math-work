import fs from "node:fs";
function verifyCubeDivisors() {
  const total=19399380n,divisors=new Set(),increasing=[],equal=[],fourth=[];
  for(let d=1n;d*d<=total;d++)if(total%d===0n){divisors.add(d);divisors.add(total/d);}
  divisors.delete(1n);
  const encode = original => {
    let rem=original, c=0n;
    function baseWidth(v){let w=10n;while(w<=v)w*=10n;return w;}
    function append(p,e){c=(c*baseWidth(p)+p)*baseWidth(e)+e;}
    for(let p=2n;p*p<=rem;p++){if(rem%p!==0n)continue;
      let e=0n;do {rem/=p;e++;}while(rem%p===0n);append(p,e);}
    if(rem>1n)append(rem,1n);
    return c;
  };
  for(const m of divisors){
    const n=m**3n,c=encode(n),v=m**4n,a=encode(v);
    if(c>n)increasing.push({base:Number(m),input:String(n),encoded:String(c)});
    if(c===n)equal.push(Number(m));if(a>=v)fourth.push({base:Number(m),input:String(v),encoded:String(a)});
  }
  increasing.sort((x,y)=>x.base-y.base);fourth.sort((x,y)=>x.base-y.base);
  return {divisor_count:divisors.size,increasing,fixed:equal,nondecreasing_fourths_within_divisors:fourth};
}
const replay=verifyCubeDivisors();
const expected=JSON.parse(fs.readFileSync(new URL("./cube-fourth-exceptions.json",import.meta.url)));
if(replay.divisor_count!==383 || replay.fixed.length!==0 || JSON.stringify(replay.increasing)!==JSON.stringify(expected.finite_cube.exceptions.map(v=>({base:v.base,input:v.input,encoded:v.encoded}))) || JSON.stringify(replay.nondecreasing_fourths_within_divisors.map(v=>v.base))!==JSON.stringify(expected.direct.fourth)) throw Error("independent original encoding replay differs");
console.log(JSON.stringify(replay,null,2));
