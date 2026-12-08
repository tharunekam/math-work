const fs = require("node:fs");
const path = require("node:path");
const dir = __dirname;
const expectedParts = new Map([[8,4],[9,8],[10,8],[11,8],[12,8],[13,2],[14,1]]);
const observed = Array(64).fill(0);
const ranks = [];
const sum = (rows, key) => rows.reduce((s, row) => s + row[key], 0);
function combine(rows) {
  const heaviest = rows.reduce((a,b) => a.max_right_states>b.max_right_states ? a : b);
  return {
    survivors: sum(rows,"survivors"),
    right_states: sum(rows,"right_states"),
    root_closures: sum(rows,"root_closures"),
    possible_pairs: sum(rows,"possible_pairs"),
    applied_filters: sum(rows,"applied_filters"),
    viable_prefixes: sum(rows,"viable_prefixes"),
    physical_prefixes: sum(rows,"physical_prefixes"),
    max_depth: Math.max(...rows.map(row => row.max_depth)),
    max_right_states: heaviest.max_right_states,
    heaviest_word: heaviest.heaviest_word
  };
}
const all=[];
for (const [rank,parts] of expectedParts) {
  const rows=[];
  for(let shard=0;shard<parts;shard++) {
    const filename = "k"+rank+"-"+shard+"of"+parts+".json";
    const row=JSON.parse(fs.readFileSync(path.join(dir,"shards",filename),"utf8"));
    if (row.suffix_rank !== rank || row.parts !== parts || row.shard !== shard) throw Error(filename);
    if (row.six_bit_prefixes.length !== 64 || row.six_bit_prefixes.reduce((a,b)=>a+b,0) !== row.survivors) throw Error("bad histogram: "+filename);
    row.six_bit_prefixes.forEach((n,i) => observed[i]+=n);
    rows.push(row);
    all.push(row);
  }
  if (!rows.every(r => r.physical_suffixes === rows[0].physical_suffixes)) throw Error("suffix census "+rank);
  ranks.push({suffix_rank:rank,physical_suffixes:rows[0].physical_suffixes,...combine(rows)});
}
for(let i=0;i<64;i++) {
  const filename=String(i).padStart(2,"0")+".json";
  const other=JSON.parse(fs.readFileSync(path.join(dir,"../integral-cover/rank21-shards",filename),"utf8"));
  if (other.prefix !== i || other.boards !== observed[i]) throw Error("independent physical census differs at prefix "+i);
}
const total=combine(all);
if (total.survivors !== 8281508 || total.right_states !== 346510118) throw Error("independent aggregate differs");
console.log(JSON.stringify({total,by_suffix_rank:ranks,least_six_bits:observed},null,2));
