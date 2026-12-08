import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

function verifyProfiles(source, packet) {
  const expected = {12: 15, 13: 3};
  let pairs = 0;
  for (const n of [12, 13]) {
    const records = packet.rows.filter(row => row.order === n);
    if (records.length !== expected[n]) throw Error("Wrong number of rows");
    const block = source.match(new RegExp("def words"+n+" : List String := \\[([\\s\\S]*?)\\]"))[1];
    const words = [...block.matchAll(/"([0-5]+)"/g)].map(match => match[1]);
    if (new Set(words).size !== expected[n]) throw Error("Wrong source catalogue");
    for (const [index, row] of records.entries()) {
      if (row.word !== words[index] || row.index !== index) throw Error("Wrong colour word");
      const axial = row.kind === "axial";
      const sites = axial ? row.axial_sites : row.clockwise_slots;
      if (sites.length !== n || new Set(sites.map(JSON.stringify)).size !== n) throw Error("Repeated site");
      const order = axial ? 0 : Number(row.kind.match(/R(\d+)/)[1]);
      const center = sites.includes(-1);
      const assignment = axial ? row.labels : row.label_to_chord_offset;
      const count = new Map();
      let next = 0;
      for (let i=0; i<n; i++) for (let j=i+1; j<n; j++) {
        let value;
        if (axial) {
          const u = sites[i][0]-sites[j][0], v = sites[i][1]-sites[j][1];
          if (!Number.isInteger(u) || !Number.isInteger(v)) throw Error("Noninteger lattice displacement");
          value = u*u+u*v+v*v;
        } else if (sites[i] === -1 || sites[j] === -1) {
          value = order % 6 === 0 ? order/6 : Math.floor(order/2)+1;
        } else {
          const diff = Math.abs(sites[i]-sites[j]);
          value = Math.min(diff, order-diff);
        }
        if (assignment[Number(row.word[next++])] !== value) throw Error("Inconsistent labeled length");
        count.set(value, (count.get(value) ?? 0)+1);
        pairs++;
      }
      const sorted = [...count.keys()].sort((a,b) => a-b);
      if (!axial && center && order % 6 !== 0) {
        // On a unit circle chord k is shorter than its radius exactly when k<m/6.
        const radius = Math.floor(order/2)+1;
        sorted.splice(sorted.indexOf(radius),1);
        const next = sorted.findIndex(k => k>order/6);
        sorted.splice(next === -1 ? sorted.length : next,0,radius);
      }
      const squares = sorted.map(k => axial ? k :
        center && order % 6 !== 0 && k === Math.floor(order/2)+1 ? "1 (squared radius)" :
        "2-2*cos(2*pi*"+k+"/"+order+")");
      if (JSON.stringify(squares) !== JSON.stringify(row.squared_lengths)) throw Error("Wrong square ordering");
      if (JSON.stringify(sorted.map(k=>count.get(k))) !== JSON.stringify(row.counts)) throw Error("Wrong ordered histogram");
    }
  }
  return {twelve: expected[12], thirteen: expected[13], individually_verified_pairs: pairs};
}

const source = readFileSync(process.argv[2]);
const data = JSON.parse(readFileSync(process.argv[3], "utf8"));
const sha = createHash("sha1").update(Buffer.from("blob "+source.length+"\0")).update(source).digest("hex");
if (sha !== data.source_git_blob) throw Error("Wrong SixColourWords revision");
console.log(JSON.stringify(verifyProfiles(source.toString("utf8"), data)));
