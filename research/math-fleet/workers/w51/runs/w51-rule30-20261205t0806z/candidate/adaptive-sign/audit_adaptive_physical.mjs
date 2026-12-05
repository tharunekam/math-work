// Replay decision trees directly on complete Rule 30 rows around a single seed.
const anyOrder = [16,[1,false,[3,[4,false,[5,true,false]],false]],[12,[14,[18,false,[7,true,false]],false],[3,[5,[1,false,true],false],[9,false,[11,true,false]]]]];
const chronological = [3,[8,[9,false,[10,[13,false,[14,false,true]],false]],[9,false,[10,false,[11,[12,false,true],false]]]],[8,[9,false,[11,[12,false,true],false]],[9,false,[11,[16,false,[18,false,true]],false]]]];
const assert = h => { if (!h) throw Error('certificate mismatch'); };
const rows = [1n];
for (let t = 0; t < 530; t++) {
  const row = rows[t];
  rows.push((row << 2n) ^ ((row << 1n) | row));
}
function actual(x) {
  let word = 0, d = Math.abs(x);
  for (let r = 0; r < 19; r++) {
    const t = d+r;
    word += Number(rows[t] >> BigInt(t+x) & 1n) * 2**r;
  }
  return word;
}
function answer(plan, word) {
  while (Array.isArray(plan)) {
    const [r,white,black] = plan;
    plan = word & 2**r ? black : white;
  }
  return plan;
}
function height(plan) { return Array.isArray(plan) ? 1+Math.max(height(plan[1]),height(plan[2])) : 0; }
function scheduled(plan, n) {
  return !Array.isArray(plan) || n<=plan[0] && scheduled(plan[1],plan[0]+1) && scheduled(plan[2],plan[0]+1);
}
const west = new Set(), east = new Set();
for(let x=-512;x<=512;x++){
  const word=actual(x);
  (x<0?west:east).add(word);
  assert(answer(anyOrder,word)===(x<0) && answer(chronological,word)===(x<0));
}
assert(west.size===5 && east.size===256 && height(anyOrder)===5 && height(chronological)===6 && scheduled(chronological,0));
const west4=actual(-4);
const diffs=[...east].map(x=>x^west4);
let tested=0;
const feasible=[];
function allSubsets(next, chosen, mask) {
  tested++;
  if(diffs.every(v=>v&mask)) feasible.push(chosen);
  if(chosen.length===5) return;
  for(let r=next;r<19;r++) allSubsets(r+1,[...chosen,r],mask|2**r);
}
allSubsets(0,[],0);
assert(tested===16664 && JSON.stringify(feasible)==='[[7,12,14,16,18]]');
const witness=[256,128,46,62,60,26,168,184,2,112,156,203,135,196,197,71,79,251];
function impossible(k, rows) {
  if(!rows.length) return false;
  if(!k) return true;
  for(let r=0;r<19;r++) if(rows[0]&2**r && !impossible(k-1,rows.slice(1).filter(d=>!(d&2**r)))) return false;
  return true;
}
const constraints=witness.map(x=>actual(x)^west4);
for(const age of feasible[0]) assert(impossible(5,constraints.map(x=>x&~(2**age))));
const involved=[7,12,13,14,15,16,17,18];
assert(involved.every(r=>!((actual(-1)^actual(232))&2**r)));
assert(!(actual(-1)&2**7) && !(actual(-4)&2**7));
const result={direct_signed_sites:1025, direct_cell_observations:19475, western_words:west.size, eastern_words:east.size, stored_record_tree:anyOrder, stored_record_depth:height(anyOrder), chronological_tree:chronological, chronological_depth:height(chronological), all_subsets_checked:tested, unique_five_queries_on_west_four:feasible[0], lower_bound_eastern_radii:witness, first_chronological_pair:[-1,232], shared_ages:involved};

console.log(JSON.stringify(result, null, 2));
