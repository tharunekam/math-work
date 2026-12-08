import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const [input, receipt] = process.argv.slice(2);
const raw = readFileSync(input);
const data = JSON.parse(raw);
const expected = JSON.parse(readFileSync(receipt, "utf8"));
const hash = createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
assert.equal(hash, expected.source_catalogue.git_blob);

const bases = data.patterns.map((word, index) => ({word, index})).filter(b => b.word.every(c => c < 5));
const colours = [0,1,2,3,4];
const histogram = word => colours.map(c => word.filter(x => x===c).length);
const signature = counts => [...counts].sort((a,b) => a-b).join(",");
const templates = new Set(bases.map(b => signature(histogram(b.word))));
const answers = [];
const total = {vectors:0, capped:0, individual:0};

for (const {word, index} of bases) {
  const original = histogram(word);
  const degrees = Array.from({length:10}, () => [0,0,0,0,0]);
  let edge = 0;
  for (let i=0; i<10; i++) {
    for (let j=i+1; j<10; j++) {
      const colour = word[edge++];
      degrees[i][colour]++;
      degrees[j][colour]++;
    }
  }
  function compositions(counts, remain) {
    if (counts.length < 4) {
      for (let k=0; k<=remain; k++) compositions([...counts,k],remain-k);
      return;
    }
    const added = [...counts,remain];
    total.vectors++;
    const full = original.map((v,c) => v+added[c]);
    if (Math.max(...full)>13) return;
    total.capped++;
    const choices = degrees.map(row => colours.filter(c => added[c]>0 &&
      templates.has(signature(full.map((value,j) => value-row[j]-Number(c===j))))));
    if (choices.some(x => x.length===0)) return;
    total.individual++;
    const used = [0,0,0,0,0];
    function assign(vertex, incoming) {
      if (vertex===10) {
        let cursor = 0;
        const lex = [];
        for (let i=0; i<10; i++) {
          for (let j=i+1; j<10; j++) lex.push(word[cursor++]);
          lex.push(incoming[i]);
        }
        answers.push({index,incoming,full,word:lex.join("")});
        return;
      }
      for (const c of choices[vertex]) {
        if (used[c]===added[c]) continue;
        used[c]++;
        assign(vertex+1,[...incoming,c]);
        used[c]--;
      }
    }
    assign(0,[]);
  }
  compositions([],10);
}
const winner=expected.sole_extension;
assert.equal(bases.length,expected.source_catalogue.five_distance_words);
assert.equal(templates.size,expected.source_catalogue.distinct_histograms);
assert.deepEqual(total,{vectors:expected.total_vectors,capped:expected.capped_vectors,
  individual:expected.pass_individual_vertex_options});
assert.deepEqual(answers,[{index:winner.source_index,incoming:winner.incoming_colour_by_old_vertex,
  full:winner.global_frequencies,word:winner.full_lex_colour_word}]);
console.log(JSON.stringify({base_templates:bases.length,histograms:templates.size,...total,answers}));
