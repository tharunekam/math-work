import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

function reviewSharpWitnesses(source) {
  const choose = (items, count) => {
    const result = [];
    function walk(start, selected) {
      if (selected.length === count) { result.push(selected.slice()); return; }
      for (let i = start; i <= items.length - (count - selected.length); i++) {
        selected.push(items[i]); walk(i + 1, selected); selected.pop();
      }
    }
    walk(0, []);
    return result;
  };
  const points = Array.from({length:16}, (_,i)=>i);
  const combinations = Object.fromEntries([3,4,5,6].map(n=>[n,choose(points,n)]));
  const expected = {
    colorBits: {evenCount:11,spans:{"12":11},four:[],five:["3,15"]},
    fourBits: {evenCount:14,spans:{"11":7,"12":7},four:["1,13","2,13"],five:[]}
  };
  const rows = {};
  for (const name of Object.keys(expected)) {
    const match = source.match(new RegExp("def "+name+" : Nat := ([0-9]+)"));
    if (!match) throw Error("missing exact witness " + name);
    const bits = BigInt(match[1]);
    const colors = new Map(combinations[3].map((triple,index)=>[triple.join(","),Number((bits>>BigInt(index))&1n)]));
    const paint = triple => colors.get(triple.join(","));
    const monochromatic = (items,color) => choose(items,3).every(triple=>paint(triple)===color);
    const adjacent = (items,color) => items.slice(0,-2).every((_,i)=>paint(items.slice(i,i+3))===color);
    const even = items => choose(items,4).every(([a,b,c,d])=>(paint([a,b,c])^paint([a,b,d])^paint([a,c,d])^paint([b,c,d]))===0);
    const signs = [[6,7,8],[7,8,9],[6,7,9],[6,8,9],[3,4,5],[10,11,12],[7,9,10]].map(paint);
    if(JSON.stringify(signs)!==JSON.stringify([1,0,1,1,0,1,0]))throw Error("H2 signs differ");
    for(const [a,b,c,d] of combinations[4]){
      const u=paint([a,b,c]),v=paint([a,b,d]),w=paint([a,c,d]),x=paint([b,c,d]);
      if(!((u===v&&v===w)||(u===v&&w===x)||(v===w&&w===x)))throw Error("invalid packet");
    }
    let equivalenceChecks=0;
    const chains={};
    for(const n of [3,4,5,6])for(const color of [0,1]){
      chains[n+","+color]=[];
      for(const items of combinations[n]){
        const first=adjacent(items,color),second=monochromatic(items,color);
        if(first!==second)throw Error("adjacent and all-triple predicates differ");
        equivalenceChecks++;
        if(second)chains[n+","+color].push(items);
      }
    }
    if(chains["5,1"].length!==0||chains["6,0"].length!==0||chains["5,0"].length===0)throw Error("original monochromatic exclusions differ");
    const sets=combinations[6].filter(even);
    const spans={};
    for(const items of sets){
      const span=items.at(-1)-items[0];spans[span]=(spans[span]||0)+1;
      const lo=items[0],hi=items.at(-1);
      const negative=[lo,...items.slice(1,-1).filter(x=>paint([lo,x,hi])===0),hi];
      const positive=[lo,...items.slice(1,-1).filter(x=>paint([lo,x,hi])===1),hi];
      if(!monochromatic(negative,0)||!monochromatic(positive,1))throw Error("parity-to-chain reconstruction failed");
      if(!((negative.length===4&&positive.length===4)||(negative.length===5&&positive.length===3)))throw Error("invalid shape");
    }
    const joined={four:[],five:[]};
    const unions=new Set();
    for(const [label,n,m]of[["four",4,4],["five",5,3]]){
      for(const negative of chains[n+",0"])for(const positive of chains[m+",1"]){
        if(negative[0]!==positive[0]||negative.at(-1)!==positive.at(-1))continue;
        const union=[...new Set([...negative,...positive])].sort((a,b)=>a-b);
        if(union.length!==6||!even(union))throw Error("chain-to-parity reconstruction failed");
        joined[label].push({negative,positive});
        unions.add(union.join(","));
      }
    }
    const endpoints=label=>[...new Set(joined[label].map(pair=>pair.negative[0]+","+pair.negative.at(-1)))].sort();
    const actual={evenCount:sets.length,spans,four:endpoints("four"),five:endpoints("five")};
    if(JSON.stringify(actual)!==JSON.stringify(expected[name]))throw Error("sharp witness spectrum differs");
    if(unions.size!==sets.length||sets.some(items=>!unions.has(items.join(","))))throw Error("finite-set and joined-chain inventories differ");
    rows[name]={
      bit_length:bits.toString(2).length,packet_checks:combinations[4].length,
      chain_equivalence_checks:equivalenceChecks,
      true_five_sets:chains["5,1"].length,false_five_sets:chains["5,0"].length,false_six_sets:chains["6,0"].length,
      six_sets_examined:combinations[6].length,even_six_sets:sets.length,span_distribution:spans,
      four_four_endpoint_pairs:endpoints("four"),five_three_endpoint_pairs:endpoints("five"),
      joined_pair_count:joined.four.length+joined.five.length,
      parity_and_joined_union_inventories_identical:true
    };
  }
  return {status:"passed",method:"Independent direct lexicographic triple enumeration and exhaustive finite-subset comparison",points:16,witnesses:rows};
}

const source = readFileSync(new URL("../EndpointWitness.lean", import.meta.url), "utf8");
const report = reviewSharpWitnesses(source);
report.source_sha256 = createHash("sha256").update(source).digest("hex");
report.source_git_blob = createHash("sha1").update("blob " + Buffer.byteLength(source) + "\0").update(source).digest("hex");
report.accepted_source_commit = "ab6c4597a8eb406cf415deadd98d31930ea0f264";
process.stdout.write(JSON.stringify(report, null, 2) + "\n");
