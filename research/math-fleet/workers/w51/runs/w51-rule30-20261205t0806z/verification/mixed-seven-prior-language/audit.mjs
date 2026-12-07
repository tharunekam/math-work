import {readFileSync} from "node:fs"
import {fileURLToPath} from "node:url"
import {dirname,join} from "node:path"
import {createHash} from "node:crypto"
import {deepStrictEqual} from "node:assert/strict"

const directory=dirname(fileURLToPath(import.meta.url))
const text=readFileSync(join(directory,"Rule30LongRunTails.lean"),"utf8")
const expected=JSON.parse(readFileSync(join(directory,"comparison.json"),"utf8"))
deepStrictEqual(Buffer.byteLength(text,"utf8"),expected.sponsor.bytes)
deepStrictEqual(createHash("sha256").update(text,"utf8").digest("hex"),expected.sponsor.sha256)
deepStrictEqual(createHash("sha1").update("blob "+Buffer.byteLength(text,"utf8")+"\0").update(text,"utf8").digest("hex"),expected.sponsor.git_blob)

function auditMixedComparison(sponsorSource) {
  const parse = bit => JSON.parse(sponsorSource.match(new RegExp("def minDfa35Next" + bit + " : List Nat := (\\[[^\\n]+\\])"))[1]);
  const rows = [parse(0), parse(1)];
  if (rows.some(row => row.length !== 35 || row.some(value => value < 0 || value > 35))) throw Error("Invalid published DFA");
  function accepted(bits) {
    let state = 0;
    for (const bit of bits) {
      state = rows[bit][state] ?? 35;
      if (state >= 35) return false;
    }
    return true;
  }
  function tile(kind, length) {
    return kind === 0 ? [0, ...Array(length).fill(1)] : [1, 1, 1, 1, ...Array(length).fill(0), 1, 0];
  }
  function image(width, states, boundary) {
    const next = new Set();
    for (const state of states) {
      for (const outside of [0, 1]) {
        let value = 0;
        for (let index = 0; index < width; index++) {
          const west = index === 0 ? boundary : (state >> (index - 1)) & 1;
          const center = (state >> index) & 1;
          const east = index + 1 === width ? outside : (state >> (index + 1)) & 1;
          value |= (west ^ (center | east)) << index;
        }
        next.add(value);
      }
    }
    return next;
  }
  const full = width => new Set(Array.from({length: 2 ** width}, (_, index) => index));
  const sorted = states => [...states].sort((a, b) => a - b);
  const mask = states => [...states].reduce((value, state) => value | (1n << BigInt(state)), 0n).toString(16);
  let shield = full(5);
  for (let count = 0; count < 9; count++) shield = image(5, shield, 1);
  if (mask(shield) !== "44444444") throw Error("Published initial strip set mismatch");
  const words = {
    period21: [...tile(0, 7), ...tile(1, 7)],
    period29: [...tile(0, 7), ...tile(0, 7), ...tile(1, 7)]
  };
  const basin = Array.from({length: 64}, (_, index) => index)
    .filter(index => (0x4445444544454445n >> BigInt(index)) & 1n);
  const results = {};
  for (const [name, word] of Object.entries(words)) {
    const rotations = [];
    for (let offset = 0; offset < word.length; offset++) {
      const rotated = word.slice(offset).concat(word.slice(0, offset));
      if (!rotated.slice(0, 9).every(bit => bit === 1)) continue;
      const tail = rotated.slice(9);
      let states = new Set(shield);
      let failure = null;
      for (let time = 0; time < tail.length; time++) {
        if (tail[time] === 0 && new Set([...states].map(state => state & 1)).size !== 1) {
          failure = time;
          break;
        }
        states = image(5, states, tail[time]);
      }
      const dfaAccepted = accepted(tail);
      if (dfaAccepted !== (failure === null)) throw Error("Scalar physical strip disagrees with the published DFA");
      rotations.push({offset, tail: tail.join(""), dfa_accepted: dfaAccepted,
        scalar_accepted: failure === null, first_failure: failure, final_or_failed_states: sorted(states)});
    }
    let captured = full(6);
    for (const bit of word.concat(word)) captured = image(6, captured, bit);
    if ([...captured].some(state => !basin.includes(state))) throw Error("Two-word capture failed");
    let stable = new Set(basin);
    const whiteObservations = [];
    for (let time = 0; time < word.length; time++) {
      if (word[time] === 0) {
        const observed = [...new Set([...stable].map(state => state & 1))];
        if (observed.length !== 1) throw Error("White-tick determinism failed");
        whiteObservations.push({time, right_column: observed[0], state_count: stable.size});
      }
      stable = image(6, stable, word[time]);
    }
    if ([...stable].some(state => !basin.includes(state))) throw Error("Basin closure failed");
    const primitive = Array.from({length: word.length - 1}, (_, index) => index + 1)
      .every(offset => word.some((bit, index) => bit !== word[(index + offset) % word.length]));
    if (!primitive) throw Error("Unexpected shorter rotation period");
    results[name] = {
      word: word.join(""), length: word.length, primitive,
      rotations_inspected: word.length, eligible_rotations: rotations,
      after_two_words: sorted(captured), basin, closed_basin_image: sorted(stable),
      white_observations: whiteObservations
    };
  }
  if (results.period21.eligible_rotations.length !== 3 ||
      results.period21.eligible_rotations.some(row => !row.dfa_accepted)) throw Error("Period-21 comparison changed");
  if (results.period29.eligible_rotations.length !== 3 ||
      results.period29.eligible_rotations.some(row => row.dfa_accepted)) throw Error("Period-29 comparison changed");
  return {scope: "Exact comparison with the published width-five tail language after a nine-black prefix",
    scalar_rule: "west XOR (center OR east)", published_initial_mask_hex: mask(shield),
    published_dfa: rows, results, new_kernel_run: false, lean_status: "PENDING"};
}

deepStrictEqual(auditMixedComparison(text),expected.comparison)
console.log(JSON.stringify({exit_status:0,period21_covered_rotations:[1,2,3],period29_rejected_rotations:[9,10,11],scalar_widths:[5,6],new_kernel_run:false}))
