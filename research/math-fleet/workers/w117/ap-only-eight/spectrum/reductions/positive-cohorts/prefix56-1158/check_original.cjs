const fs = require("node:fs");
function checkOriginal(db,guard,encoded){const w=Buffer.from(encoded, "base64"),bit=Array.from({length:279},(_,i)=>1n<<BigInt(i)),edge=[],masks=[],pairs=Array(279).fill(0n),third=Array.from({length:279},()=>Array(279).fill(0n));let units=0n;for(const row of db){if(row[0]>0){edge.push(row);masks.push(row.reduce((a,x)=>a|bit[x],0n))}else{const c=row.map(x=>-x);if(c.length===1)units|=bit[c[0]];else if(c.length===2){pairs[c[0]]|=bit[c[1]];pairs[c[1]]|=bit[c[0]]}else for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)third[c[i]][c[j]]|=bit[c[3-i-j]]}}if(edge.length!==2279||db.length!==21602)throw Error("CNF inventory");
let pos=0,mdepth=0,stats=[0,0,0],red=[];function put(b,x){if(b&bit[x])throw Error("illegal red");let z=b|pairs[x];for(const y of red)z|=third[x][y];return z}function descend(B,R,d){if(pos*2>=w.length)throw Error("short tape");const id=w[2*pos]+256*w[2*pos+1]-1;pos++;if(id<0||id>=edge.length||masks[id]&R)throw Error("invalid selected edge");mdepth=Math.max(mdepth,d);let children=0;for(const x of edge[id])if(!(B&bit[x])){const next=put(B,x);red.push(x);descend(next,R|bit[x],d+1);red.pop();B|=bit[x];children++}stats[Math.min(children,2)]++}let b=units,r=0n;for(const x of guard)if(x<0)b|=bit[-x];for(const x of guard)if(x>0){b=put(b,x);r|=bit[x];red.push(x)}descend(b,r,0);if(2*pos!==w.length)throw Error("extra tape");return{nodes:pos,conflicts:stats[0],forced:stats[1],branch:stats[2],maxdepth:mdepth}}
function validateConsequence(database,guard,required,hints){const facts=new Set(guard);for(const [n,h] of hints.entries()){const row=database[h-1];if(!row||row.some(x=>facts.has(x)))throw Error("satisfied hint");const live=row.filter(x=>!facts.has(-x));if(live.length===1)facts.add(live[0]);else if(!required&&live.length===0&&n+1===hints.length)return true;else throw Error("invalid positive hint")}if(required&&required.every(x=>facts.has(x)))return true;throw Error("missing result")}
const [formula, record] = process.argv.slice(2);
const meta = JSON.parse(fs.readFileSync(record));
const dir = require("node:path").dirname(record);
const raw = fs.readFileSync(formula);
const hash = x => require("node:crypto").createHash("sha256").update(x).digest("hex");
if (hash(raw) !== meta.source_cnf_sha256) throw Error("wrong original formula");
const db = raw.toString().split(/\r?\n/).filter(x => /^-?\d/.test(x)).map(x => x.trim().split(/\s+/).map(Number).slice(0,-1));
validateConsequence([meta.source_six.clause], meta.guard, [-226], [1]);
const base = meta.guard.concat(-226), earlier = [];
for (const child of meta.children) {
  const actual = base.concat(earlier.map(x => -x), child.chosen_red);
  if (JSON.stringify(actual) !== JSON.stringify(child.guard)) throw Error("guard mismatch");
  const data = fs.readFileSync(require("node:path").join(dir, child.file));
  if (hash(data) !== child.sha256) throw Error("raw hash mismatch");
  const r = checkOriginal(db, actual, data.toString("base64"));
  if (r.nodes !== child.words) throw Error("incorrect length");
  earlier.push(child.chosen_red);
}
validateConsequence(db, base.concat(earlier.map(x => -x)), null, meta.all_blue_positive_rup_hints);
console.log(JSON.stringify({canonical:1158, words:meta.total_original_words, closed:true}));
