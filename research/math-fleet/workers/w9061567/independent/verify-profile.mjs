// Check the 15 indispensable (span,type) possibilities for W9061567 H3.
// Usage: node verify-profile.mjs path/to/candidate.lean
import {readFileSync} from "node:fs";

// Earliest index labels the first coordinate. Every list of indices below is strictly increasing.
function combinations(values, size) {
  if (size === 0) return [[]];
  const result = [];
  for (let i = 0; i <= values.length - size; i++) {
    for (const tail of combinations(values.slice(i + 1), size - 1)) {
      result.push([values[i], ...tail]);
    }
  }
  return result;
}


const points=Array.from({length:16},(_,i)=>i);
const triples=combinations(points,3);
const number=(a,b,c)=>256*a+16*b+c;
const PINS=[[6,7,8,1],[7,8,9,1],[5,6,7,0],[8,9,10,0],[2,3,4,0],[11,12,13,1],[7,8,10,0],[4,5,6,1]];
const cases=[[5,44,"0000000000000000000000000059008037a48000f48805120200dfb20003f7e8155a77fcea00fffbad56b90001ff100a25200fffe0557bffffbddff880512102ab4d57b0e793"],[5,53,"0000000000000000000000200049009037f4fc00fefc059b4240dfd3f003fbf0166d37fcfe00fffe05dbc90801ff080b36800fffe059b4fffffddbc800593002cda5dbc0e380"],[6,44,"000000000000000000000000000000003806000000a006000240fa9ea10352a01e4c3ffffe40fffe07fffc000001500fa720000a807d39fffe07fffa807d3903e1cffff00391"],[6,53,"c00000000000200000040020000000001086b01018b0c70002d85fdff043fac31e0117fffe10ffb0c7c06ffc21ff618f0080000b007804ffbeffc3fb0c780403e03fc07003fe"],[7,44,"000000000000000000000000000900d43a86a04050a8050203f7ffffb903deb8177ffffffe4050ac0583cd400081580b0680000ac0583cffae07dffae05c3f03e1c7fff0e3f0"],[7,53,"0800480489d1a4600234600cd8495895bfb5ac00f6ac359b4246ffd6f003fab01e6d3ffdbe00ffae07db8918008d180336000ff8c07db0ffae37dbc8c019b003edc7ffc6c380"],[8,44,"000000000000000000000000000000003a04000040a006000600fa90000352a29e4c3ffc0000fffffffff8000081500fa7200ffffffffffffffffffa807d3903e1cfd3900391"],[8,53,"800000000080200006040000000000141284f050fcf8860000ffdff7fbfffffa1f0ff7fdfefffffe86c0f9ec01fffc0d80c00fffe00006fffe86c0f8000000000007c3f01bfe"],[9,44,"000000000000000000000000000901d13ea6884044a8071207feffdeb1035ab01e6c3ffe884044ac079b0d000001500f2600000ac07db8dfbe07fffac07db803e1c7fff00381"],[9,53,"8800400400d03c0002040020000800901ff7fc00daa4078942537ffff8037efa7f3fdffffe00dfbe07cfeffc0081400800000408004000dfbebfcffa407c9403e0f7cff053ec"],[10,44,"000000000000000000000000000901d43a86a04050a0050207f6ffdfb103da90160d3ffea04050a40583cd000081480b0680000a40583cffbe07fffa40583c03e1f7fff0e3f0"],[10,53,"0000000001fc200000040020000b51f53fe7a810d4a8a70207d4ffdea04352a29e0c3ffea81014a8a7c39800000000000000000a807c39ffbeffc3ba8a7c3903e1cfc39003f1"],[11,44,"0b487feffffffff20695203e1e0ffdfffffffe40d7a407c3e7fffffff9014a90170f3ffea44052a405834d00008100000000000a405834dfbe07fffa407c3e03e1f7fff0e3f0"],[11,53,"000000000000000000000020004b1891be378c00c68c37bb0204f8de30031a30deec3e7f9e00cf9e37ff8d18000d186fff000008c07ff8cf9e7ffff8c37ff803ffc7ff808201"],[12,53,"000000000000000000000030001841943ea4200050a8870206d7fff08003febaff0fbffc2000ffae87c3e80000a1500f06000ffbeffc3fffbefffffac0783403e1c7c3e003f0"]];
function fail(reason){throw Error(reason);}

function checkExamples(){
  for(const [span,mode,hex] of cases){
    if(!/^[0-9a-f]{140}$/.test(hex))fail("bad witness encoding");
    const bits=BigInt("0x"+hex).toString(2).padStart(560,"0");
    const signs=new Map(triples.map((t,i)=>[number(...t),Number(bits[i])]));
    const g=t=>signs.get(number(...t));
    if(!PINS.every(([a,b,c,t])=>g([a,b,c])===t))fail("wrong pin");
    for(const q of combinations(points,4)){
      const [a,b,c,d]=combinations(q,3).map(g);
      if(!((a===b&&b===c)||(a===b&&c===d)||(b===c&&c===d)))fail("packet");
    }
    const mono=(k,t)=>combinations(points,k).some(s=>combinations(s,3).every(q=>g(q)===t));
    if(mono(5,1)||mono(6,0)||!mono(5,0))fail("monochromatic subset");
    const chains=new Set();
    for(const k of [3,4,5])for(const s of combinations(points,k)){
      const vals=s.slice(2).map((_,i)=>g(s.slice(i,i+3)));
      if(vals.every(x=>x===vals[0]))chains.add([s[0],s.at(-1),k,vals[0]].join());
    }
    let count=0;
    for(const [a,b] of combinations(points,2))for(const [k,m] of [[4,4],[5,3]]){
      if(!chains.has([a,b,k,0].join())||!chains.has([a,b,m,1].join()))continue;
      if(b-a!==span || 10*k+m!==mode)fail("unexpected endpoint/type");
      count++;
    }
    if(!count)fail("missing endpoint/type");
  }
}

function checkTables(source){
  const n=1040, boundary=3539, length=6180, base=6179, lw=11, rw=14;
  const m=source.match(/def physical\s*:\s*Array Nat\s*:=\s*#\[([^\]]*)\]/);
  if(!m)fail("missing physical atom table");
  const keys=triples.map(t=>number(...t));
  for(let tag=1;tag<=4;tag++)for(const [a,b] of combinations(points,2))keys.push(4096+tag*256+a*16+b);
  const original=new Map(keys.map((k,i)=>[k,i+1])), used=m[1].split(",").map(s=>original.get(Number(s.trim())));
  if(used.length!==560||new Set(used).size!==560||used.some(x=>!x))fail("atom mapping");

  const C=new Map();const add=(c,t=null)=>C.set(c.join(),t);
  const v=(a,b,c)=>original.get(number(a,b,c)), aux=(k,a,b)=>original.get(4096+256*k+16*a+b);
  for(const q of combinations(points,4))for(const [a,b,c] of combinations(combinations(q,3).map(t=>v(...t)),3)){
    add([a,-b,c]);add([-a,b,-c]);
  }
  for(const [a,b,c,d,e] of combinations(points,5))add([-v(a,b,c),-v(b,c,d),-v(c,d,e)]);
  for(const [a,b,c,d,e,f] of combinations(points,6))add([v(a,b,c),v(b,c,d),v(c,d,e),v(d,e,f)]);
  for(const [a,b] of combinations(points,2)){
    const mid=points.filter(x=>a<x&&x<b), span=b-a;
    if(5<=span&&span<=11)add([-aux(3,a,b),-aux(2,a,b)],"endpoint");
    if(5<=span&&span<=12)add([-aux(1,a,b),-aux(4,a,b)],"endpoint");
    for(const x of mid)add([-v(a,x,b),aux(1,a,b)]);
    for(const [x,y] of combinations(mid,2)){add([-v(a,x,y),-v(x,y,b),aux(3,a,b)]);add([v(a,x,y),v(x,y,b),aux(2,a,b)]);}
    for(const [x,y,z] of combinations(mid,3))add([v(a,x,y),v(x,y,z),v(y,z,b),aux(4,a,b)]);
  }
  for(const [a,b,c,t] of PINS)add([(t?1:-1)*v(a,b,c)]);
  function table(name){
    const pieces=[];
    for(const x of source.matchAll(new RegExp("^def "+name+"(\\d+)\\s*:\\s*Array Nat\\s*:=\\s*#\\[([^\\]]*)\\]","gm"))){
      const i=Number(x[1]);if(pieces[i])fail("duplicate array");
      pieces[i]=x[2].split(",").map(s=>BigInt(s.trim()));
    }
    return pieces.flat();
  }
  function unpack(x,w){
    const out=[],shift=BigInt(w),mask=(1n<<shift)-1n;
    while(x>1n){out.push(Number(x&mask));x>>=shift;}
    if(x!==1n)fail("wrong sentinel");
    return out;
  }
  const db=table("lit").map(k=>unpack(k,lw).map(l=>(l%2?1:-1)*used[l>>1]));
  const reason=table("reason").map(k=>unpack(k,rw)), grammar=table("pair").flatMap(k=>unpack(k,rw));
  if(db.length!==length || reason.length!==length-boundary || grammar.length!==2*3724)fail("table lengths");
  function expand(t){
    if(t<base)return [t];
    const j=2*(t-base), a=grammar[j], b=grammar[j+1];
    if(a===undefined||b===undefined||a>=t||b>=t)fail("invalid grammar");
    return [...expand(a),...expand(b)];
  }
  let endpointClauses=0;
  for(let i=0;i<boundary;i++){
    const key=db[i].join();if(!C.has(key))fail("source row "+i);
    if(C.get(key)==="endpoint")endpointClauses++;
  }
  for(let i=boundary;i<length;i++){
    const hints=reason[i-boundary].flatMap(expand), value=new Int8Array(n+1);
    for(const l of db[i])value[Math.abs(l)]=-Math.sign(l);
    if(!hints.length)fail("missing conflict");
    for(const [j,h] of hints.entries()){
      if(h<0||h>=i)fail("forward hint");
      let free=0, unit=0;
      for(const l of db[h]){
        const v=value[Math.abs(l)]*Math.sign(l);
        if(v>0)fail("satisfied hint");
        if(v===0){free++;unit=l;}
      }
      if(j===hints.length-1){if(free)fail("missing contradiction");}
      else{if(free!==1)fail("nonunit hint");value[Math.abs(unit)]=Math.sign(unit);}
    }
  }
  if(db.at(-1).length!==0||endpointClauses!==91)fail("final accounting");
  return {sourceClauses:boundary,learnedClauses:length-boundary,endpointClauses,sharpModels:cases.length};
}

checkExamples();
console.log(JSON.stringify(checkTables(readFileSync(process.argv[2],"utf8")),null,2));
