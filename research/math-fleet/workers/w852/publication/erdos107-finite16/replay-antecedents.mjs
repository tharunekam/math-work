import {readFileSync} from 'node:fs';
function replay(source) {
  const numbers = name => {
    const row = source.split("\n").find(line => line.startsWith("def "+name+" : Array Nat := #["));
    if(!row) throw Error(name);
    return row.slice(row.indexOf("#[")+2,row.lastIndexOf("]")).split(",").filter(Boolean).map(s=>BigInt(s.trim()));
  };
  function decode(prefix, blocks, bits, aBits, bBits, limit) {
    const first=numbers(prefix+"A"), second=numbers(prefix+"B"), out=[];
    const valueMask=(1n<<BigInt(bits))-1n;
    for(let b=0;b<blocks;b++) for(let packed of numbers(prefix+b)) {
      const row=[];
      while(packed>1n) {
        if(row.length>=limit) throw Error("Overlong packed row");
        let word;
        if((packed&1n)===0n) {
          const off=(packed>>1n)&((1n<<BigInt(aBits))-1n);
          word=(first[b]>>(BigInt(bits)*off))&valueMask;
          packed>>=BigInt(1+aBits);
        }else if((packed&3n)===1n) {
          const off=(packed>>2n)&((1n<<BigInt(bBits))-1n);
          word=(second[b]>>(BigInt(bits)*off))&valueMask;
          packed>>=BigInt(2+bBits);
        }else {
          word=(packed>>2n)&valueMask;packed>>=BigInt(2+bits);
        }
        row.push(Number(word));
      }
      out.push(row);
    }
    return out;
  }
  const db=decode("lit",16,10,5,6,18),hints=decode("reason",6,11,6,7,104);
  const total=db.length, inputs=1331;
  if(total!==2008 || hints.length!==677 || db[total-1].length!==0) throw Error("Wrong dimensions");
  let reasons=0, propagated=0;
  const dependencies=[];
  for(let i=inputs;i<total;i++) {
    const negated=new Set(db[i]),used=[];
    let contradiction=false;
    for(const j of hints[i-inputs]) {
      if(j>=i || j<0 || contradiction) throw Error("Invalid antecedent for row "+i);
      const left=db[j].filter(x=>!negated.has(x));
      reasons++;used.push(j);
      if(left.length===0) contradiction=true;
      else if(left.length===1) {negated.add(left[0]^1);propagated++;}
      else throw Error("Nonunit hint at "+i+" "+j);
    }
    if(!contradiction) throw Error("No contradiction at "+i);
    dependencies.push(used);
  }
  const essential=new Set(),todo=[total-1];
  while(todo.length) {const k=todo.pop();if(essential.has(k))continue;essential.add(k);
    if(k>=inputs)todo.push(...dependencies[k-inputs]);}
  const physical=numbers("physical");
  const unitRows=db.slice(0,inputs).map((cl,i)=>({cl,i})).filter(({cl})=>cl.length===1)
    .map(({cl,i})=>{const word=Number(physical[cl[0]>>1]);
      return {input:i,vertices:[word>>8,(word>>4)&15,word&15],value:Boolean(cl[0]&1),usedByEmpty:essential.has(i)};});
  return {inputs,derived:hints.length,reasons,propagated,emptyRow:total-1,
    inputsInClosure:[...essential].filter(i=>i<inputs).length,derivedInClosure:[...essential].filter(i=>i>=inputs).length,unitRows};
}
const checks=replay(readFileSync(process.argv[2],'utf8'));
console.log(JSON.stringify(checks,null,2));
