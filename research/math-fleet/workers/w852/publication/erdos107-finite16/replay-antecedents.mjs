import {readFileSync} from 'node:fs';
function geometricSources(physical, inputRows) {
  // Use literal representations of the registered rules. Enumerating all their
  // legal parameters avoids relying on the submitted decoder's rule classifier.
  function* choose(points, size, start = 0, prefix = []) {
    if (prefix.length === size) {
      yield prefix;
      return;
    }
    for (let i = start; i <= points.length - size + prefix.length; i++) {
      yield* choose(points, size, i + 1, [...prefix, points[i]]);
    }
  }
  const points = Array.from({length: 16}, (_, i) => i);
  const color = (a, b, c) => (a << 8) | (b << 4) | c;
  const aux = (tag, a, b) => 4096 + ((tag << 8) | (a << 4) | b);
  const yes = word => 2 * word + 1;
  const no = word => 2 * word;
  const family = new Map();
  const census = {};
  function register(name, literals) {
    const key = literals.join(",");
    if (family.has(key)) throw Error("Geometric clause collision: " + key);
    family.set(key, name);
    census[name] = (census[name] ?? 0) + 1;
  }

  for (const [a,b,c,d] of choose(points, 4)) {
    const packet = [color(a,b,c), color(a,b,d), color(a,c,d), color(b,c,d)];
    for (const [u,v,w] of choose(packet, 3)) {
      register("packet", [yes(u), no(v), yes(w)]);
      register("packet", [no(u), yes(v), no(w)]);
    }
  }
  for (const [a,b,c,d,e] of choose(points, 5)) {
    register("noTrue5", [no(color(a,b,c)), no(color(b,c,d)), no(color(c,d,e))]);
    register("end5False", [yes(color(a,b,c)), yes(color(b,c,d)), yes(color(c,d,e)), yes(aux(4,a,e))]);
  }
  for (const [a,b,c,d,e,f] of choose(points, 6)) {
    register("noFalse6", [color(a,b,c), color(b,c,d), color(c,d,e), color(d,e,f)].map(yes));
  }
  for (const [a,b,c] of choose(points, 3)) {
    register("end3True", [no(color(a,b,c)), yes(aux(1,a,c))]);
  }
  for (const [a,x,y,b] of choose(points, 4)) {
    register("end4True", [no(color(a,x,y)), no(color(x,y,b)), yes(aux(3,a,b))]);
    register("end4False", [yes(color(a,x,y)), yes(color(x,y,b)), yes(aux(2,a,b))]);
  }
  for (const [a,b] of choose(points, 2)) {
    register("joined44", [no(aux(3,a,b)), no(aux(2,a,b))]);
    register("joined35", [no(aux(1,a,b)), no(aux(4,a,b))]);
  }
  const signs = [
    [6,7,8,0], [7,8,9,0], [5,6,7,1], [8,9,10,1], [12,13,14,0],
    [6,9,11,1], [1,2,3,0], [7,8,11,0], [5,6,9,1], [11,13,14,1], [7,9,12,1]
  ];
  for (const [a,b,c,bit] of signs) register("unit", [2 * color(a,b,c) + bit]);

  const used = {};
  const seen = new Set();
  for (const [i, row] of inputRows.entries()) {
    const translated = row.map(lit => {
      const word = physical[Math.floor(lit / 2)];
      if (word === undefined) throw Error("Unknown compressed atom at " + i);
      return 2 * Number(word) + (lit & 1);
    }).join(",");
    const name = family.get(translated);
    if (name === undefined || seen.has(translated)) throw Error("Invalid or repeated premise " + i);
    seen.add(translated);
    used[name] = (used[name] ?? 0) + 1;
  }
  return {legalClauses: family.size, matchedDistinctRows: seen.size, availableByFamily: census, usedByFamily: used};
}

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
  const geometry=geometricSources(physical,db.slice(0,inputs));
  return {geometry,inputs,derived:hints.length,reasons,propagated,emptyRow:total-1,
    inputsInClosure:[...essential].filter(i=>i<inputs).length,derivedInClosure:[...essential].filter(i=>i>=inputs).length,unitRows};
}
const checks=replay(readFileSync(process.argv[2],'utf8'));
console.log(JSON.stringify(checks,null,2));
