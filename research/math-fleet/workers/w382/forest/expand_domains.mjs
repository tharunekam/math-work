import {createHash} from "node:crypto";
import {mkdirSync, readFileSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {geometricRows} from "./compress_duals.mjs";


function prefixGuards(rows, tree, population) {
  const guards = [];
  function collect(node, selected, rejected) {
    if (node[0] === "s") {
      collect(node[2], [...selected, node[1]], rejected);
      collect(node[3], selected, [...rejected, node[1]]);
      return;
    }
    const denominator = node[1];
    const weighted = node[0] === "l" ? node[2].map(index => [index, 1]) : node[2];
    const coefficients = Array(90).fill(0);
    let cost = 0;
    for (const [index, weight] of weighted) {
      cost += rows[index].capacity * weight;
      for (const point of rows[index].points) coefficients[point] += weight;
    }
    let slack = 0;
    let bonus = 0;
    for (let point = 0; point < 45; point++) {
      if (!rejected.includes(point)) slack += Math.max(0, denominator - coefficients[45+point]);
      if (selected.includes(point)) bonus += Math.max(0, coefficients[45+point] - denominator);
    }
    // With exactly population selected prefix points, their slack minus bonus
    // equals denominator*population minus their total coefficient.
    const minimum = cost + slack - denominator * (41-population) - bonus + 1;
    const baseline = Math.min(...coefficients.slice(0,45));
    guards.push({
      weights: coefficients.slice(0,45).map(value => value-baseline),
      requirement: minimum-population*baseline,
    });
  }
  collect(tree, [], []);
  return guards;
}

function enumerateGuardDomains(records, population) {
  const board = Array.from({length:45}, (_, index) => index);
  const bits = board.map(index => 1n << BigInt(index));
  const progressions = [];
  const completions = board.map(() => []);
  for (let step=1; 3*step<45; step++) {
    for (let start=0; start+3*step<45; start++) {
      const points = [start,start+step,start+2*step,start+3*step];
      const mask = points.reduce((word,point) => word | bits[point], 0n);
      progressions.push(mask);
      for (const point of points) completions[point].push(mask ^ bits[point]);
    }
  }
  const memberships = new Map();
  const statistics = [];
  for (const record of records) {
    let nodes = 0;
    const produced = new Set();
    function visit(selected, possible, count) {
      nodes++;
      if (count>population || progressions.some(mask => (mask & selected) === mask)) return;
      const needed = population-count;
      const pool = possible.filter(point =>
        !completions[point].some(mask => (mask & selected) === mask));
      if (pool.length < needed) return;
      const present = board.filter(point => (selected & bits[point]) !== 0n);
      const forced = new Set();
      const scores = new Float64Array(45);
      for (const guard of record.guards) {
        const current = present.reduce((total,point) => total+guard.weights[point], 0);
        if (current >= guard.requirement) continue;
        const ranked = pool.slice().sort((a,b) => guard.weights[b]-guard.weights[a]);
        const highest = ranked.slice(0,needed);
        const maximum = current+highest.reduce((total,point) => total+guard.weights[point], 0);
        const slack = maximum-guard.requirement;
        if (slack < 0) return;
        const replacement = ranked.length>needed ? guard.weights[ranked[needed]] : 0;
        for (const point of highest) {
          if (guard.weights[point]-replacement>slack) forced.add(point);
        }
        for (const point of pool) scores[point] += guard.weights[point]/(slack+1);
      }
      if (needed===0) {
        const mask = Number(selected);
        if (produced.has(mask)) throw Error("duplicate enumeration path");
        produced.add(mask);
        if (!memberships.has(mask)) memberships.set(mask,record.index);
        return;
      }
      if (pool.length===needed) {
        for (const point of pool) forced.add(point);
      }
      if (forced.size>0) {
        let added=0n;
        for (const point of forced) added |= bits[point];
        visit(selected | added, pool.filter(point => !forced.has(point)), count+forced.size);
        return;
      }
      const pivot = pool.reduce((a,b) => scores[b]>scores[a] ? b : a);
      const rest = pool.filter(point => point!==pivot);
      visit(selected | bits[pivot],rest,count+1);
      visit(selected,rest,count);
    }
    visit(0n,board,0);
    if (!produced.has(record.source)) throw Error("source prefix was omitted");
    statistics.push({index:record.index,profiles:produced.size,nodes});
  }
  const masks = [...memberships.keys()].sort((a,b) => a-b);
  return {
    statistics,
    masks,
    assignments: masks.map(mask => memberships.get(mask)),
    incidences: statistics.reduce((total,row) => total+row.profiles,0),
  };
}



function replayInCoordinates(records) {
  const limits = new Map([[4,3],[12,8],[18,11],[24,14]]);
  const rows = [];
  for (const [width,capacity] of limits) {
    for (let step=1; (width-1)*step<90; step++) {
      for (let start=0; start+(width-1)*step<90; start++) {
        const points = Array.from({length:width}, (_,i)=>start+i*step);
        if (points.at(-1)>=45) rows.push({points,capacity});
      }
    }
  }
  const totals = {profiles:0,nodes:0,leaves:0,weightedRows:0,denominators:{}};
  const distinct = new Set();
  for (const record of records) {
    const mask = record.mask;
    if (!Number.isSafeInteger(mask) || mask<0 || mask>=2**45 || distinct.has(mask)) throw Error("invalid prefix");
    distinct.add(mask);
    const selected = new Set(), rejected = new Set();
    for (let i=0;i<45;i++) {
      (Math.floor(mask/2**i)%2 ? selected : rejected).add(i);
    }
    if (selected.size!==21) throw Error("wrong population");
    for (let d=1;3*d<45;d++) {
      for (let a=0;a+3*d<45;a++) {
        if ([0,1,2,3].every(j=>selected.has(a+j*d))) throw Error("prefix progression");
      }
    }
    function visit(tree, yes, no) {
      totals.nodes++;
      if (tree[0]==="s") {
        const site=45+tree[1];
        if (!Number.isInteger(site) || site<45 || site>=90 || yes.has(site) || no.has(site)) throw Error("invalid split");
        const on=new Set(yes), off=new Set(no);
        on.add(site);off.add(site);
        visit(tree[2],on,no);
        visit(tree[3],yes,off);
        return;
      }
      if (!["l","r"].includes(tree[0]) || tree.length!==3) throw Error("invalid leaf");
      const denominator=tree[1];
      if (!Number.isSafeInteger(denominator) || denominator<0) throw Error("invalid denominator");
      const weights=tree[0]==="l" ? tree[2].map(id=>[id,1]) : tree[2];
      const coefficient=Array(90).fill(0);
      let cost=0;
      for (const [id,weight] of weights) {
        if (!Number.isInteger(id) || !rows[id] || !Number.isSafeInteger(weight) || weight<=0) throw Error("invalid weighted row");
        const row=rows[id];
        cost+=row.capacity*weight;
        for (const site of row.points) coefficient[site]+=weight;
        totals.weightedRows++;
      }
      let slack=0, bonus=0;
      for (let i=0;i<90;i++) {
        if (!no.has(i)) slack+=Math.max(0,denominator-coefficient[i]);
        if (yes.has(i)) bonus+=Math.max(0,coefficient[i]-denominator);
      }
      if (![cost,slack,bonus,denominator*41].every(Number.isSafeInteger)) throw Error("integer range");
      if (!(cost+slack<denominator*41+bonus)) throw Error("failed physical dual");
      totals.leaves++;
      totals.denominators[denominator]=(totals.denominators[denominator]??0)+1;
    }
    visit(record.tree,selected,rejected);
    totals.profiles++;
  }
  return totals;
}


const output = process.argv[2];
if (!output) throw Error("usage: node expand_domains.mjs OUTPUT_DIRECTORY");
const data = readFileSync(new URL("compressed21.jsonl", import.meta.url));
const original = JSON.parse(readFileSync(new URL("compressed21-receipt.json", import.meta.url)));
if (createHash("sha256").update(data).digest("hex") !== original.compressed_sha256) {
  throw Error("compressed input mismatch");
}
const records = data.toString("utf8").trim().split("\n").map(line => JSON.parse(line));
const rows = geometricRows();
const guards = records.map(([mask,tree],index) => ({
  index,
  source:mask,
  guards:prefixGuards(rows,tree,21),
}));
const result = enumerateGuardDomains(guards,21);
const assignment = result.masks.map((mask,index) => mask+" "+result.assignments[index]+"\n").join("");
const expected = readFileSync(new URL("dual-domains-assignment.txt", import.meta.url));
if (!expected.equals(Buffer.from(assignment))) throw Error("domain assignment mismatch");
const replay = replayInCoordinates(result.masks.map((mask,index) => ({
  mask,
  tree:records[result.assignments[index]][1],
})));
const archived = JSON.parse(readFileSync(new URL("dual-domains-receipt.json", import.meta.url)));
if (JSON.stringify(replay) !== JSON.stringify(archived.independent_physical_replay)) {
  throw Error("independent physical replay mismatch");
}
mkdirSync(output,{recursive:true});
writeFileSync(join(output,"guards.json"),JSON.stringify(guards)+"\n");
writeFileSync(join(output,"dual-domains-assignment.txt"),assignment);
writeFileSync(join(output,"domain-enumeration.json"),JSON.stringify(result.statistics,null,2)+"\n");
console.log(JSON.stringify({
  profiles:result.masks.length,
  incidences:result.incidences,
  nodes:result.statistics.reduce((total,row) => total+row.nodes,0),
  assignment_sha256:createHash("sha256").update(assignment).digest("hex"),
  byte_identical:true,
  independent_physical_replay:replay,
},null,2));
