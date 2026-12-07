/* Independent ordinary replay of closed4 in the exact submitted P110 H3 source.
   Run with Node and the original H3 Lean file as the sole argument.
   The output records arithmetic checks and the source identity.
*/
"use strict";

const boardMask = (1n << 218n) - 1n;
const blueProgressions = [];
for (let difference = 1; difference <= 15; difference++) {
  for (let first = 0; first + 14 * difference < 218; first++) {
    let mask = 0n;
    for (let i = 0; i < 15; i++) mask |= 1n << BigInt(first + i * difference);
    blueProgressions.push(mask);
  }
}

function ensure(ok, message) {
  if (!ok) throw new Error(message);
}

function parseSourceTree(source) {
  const proof = /private theorem closed4[^\n]*:=\s*([\s\S]*?)\nprivate /.exec(source);
  ensure(proof, "Missing closed4");
  const tokenPattern = /0x[0-9a-f]+|[0-9]+|br|chunk|[()]/g;
  ensure(proof[1].replace(tokenPattern, "").trim() === "", "Unexpected proof syntax");
  const tokens = proof[1].match(tokenPattern);
  let position = 0;
  const leaf = () => ({ point: 255, size: 1, height: 0 });

  function branch(point, left, right) {
    ensure(point < 218, "Branch point outside the board");
    return { point, left, right, size: left.size + right.size,
             height: 1 + Math.max(left.height, right.height) };
  }

  function decodeCollect(code, height) {
    if ((code & 1n) === 0n) return [leaf(), code >> 1n];
    ensure(height > 0, "Insufficient collect height");
    const point = Number((code >> 1n) & 255n);
    const [left, tail] = decodeCollect(code >> 9n, height - 1);
    const [right, rest] = decodeCollect(tail, height - 1);
    return [branch(point, left, right), rest];
  }

  function decodePacket(tape, fuel) {
    ensure(fuel > 0, "Insufficient packet fuel");
    if (tape & 1n) {
      const point = Number((tape >> 1n) & 255n);
      const [left, tail] = decodePacket(tape >> 9n, fuel - 1);
      const [right, rest] = decodePacket(tail, fuel - 1);
      return [branch(point, left, right), rest];
    }
    const exponent = Number((tape >> 1n) & 7n);
    const height = Number((tape >> 4n) & 31n);
    const width = Number((tape >> 9n) & 2047n);
    const code = (tape >> 20n) & ((1n << BigInt(width)) - 1n);
    const [tree, tail] = decodeCollect(code, height);
    ensure(tail === 0n && tree.size <= 2 ** exponent, "Invalid terminal block");
    return [tree, tape >> BigInt(20 + width)];
  }

  function parseExpression() {
    ensure(tokens[position++] === "(", "Missing opening parenthesis");
    const constructor = tokens[position++];
    let tree;
    if (constructor === "br") {
      const point = Number(tokens[position++]);
      tree = branch(point, parseExpression(), parseExpression());
    } else {
      ensure(constructor === "chunk", "Unexpected proof constructor");
      const fuel = Number(tokens[position++]);
      const tape = BigInt(tokens[position++]);
      let tail;
      [tree, tail] = decodePacket(tape, fuel);
      ensure(tail === 0n, "Unconsumed packet tape");
    }
    ensure(tokens[position++] === ")", "Missing closing parenthesis");
    return tree;
  }

  const tree = parseExpression();
  ensure(position === tokens.length, "Unconsumed proof expression");
  const red = /(?:private )?def red4 : Nat := (0x[0-9a-f]+)/.exec(source);
  const blue = /(?:private )?def blue4 : Nat := (0x[0-9a-f]+)/.exec(source);
  ensure(red && blue, "Missing original seed masks");
  return { tree, red: BigInt(red[1]), blue: BigInt(blue[1]) };
}

function propagate(red, blue) {
  let nextBlue = blue;
  for (let difference = 1; difference <= 108; difference++) {
    const d = BigInt(difference);
    nextBlue |= ((red >> d) & (red >> (2n*d))) |
                ((red & (red >> (2n*d))) << d) |
                ((red & (red >> d)) << (2n*d));
  }
  nextBlue &= boardMask;
  const absent = boardMask ^ nextBlue;
  let nextRed = red;
  for (const progression of blueProgressions) {
    const missing = progression & absent;
    if (missing === 0n) nextRed |= progression;
    else if ((missing & (missing - 1n)) === 0n) nextRed |= missing;
  }
  return [nextRed & boardMask, nextBlue];
}

function advance(red, blue, rounds) {
  for (let i = 0; i < rounds; i++) [red, blue] = propagate(red, blue);
  return [red, blue];
}

function choosePoint(red, blue) {
  const unknown = boardMask & (boardMask ^ red) & (boardMask ^ blue);
  const absent = boardMask ^ blue;
  let pairs = 0n;
  for (const progression of blueProgressions) {
    const missing = progression & absent;
    if (missing === 0n) continue;
    const remainder = missing & (missing - 1n);
    if (remainder !== 0n && (remainder & (remainder - 1n)) === 0n &&
        (missing & unknown) === missing) pairs |= missing;
  }
  const pool = pairs || unknown;
  return pool & -pool;
}

function collectedLeaves(tree, red, blue) {
  const output = [];
  function visit(node, r, b) {
    if (node.point === 255) {
      output.push([r, b]);
      return;
    }
    const point = 1n << BigInt(node.point);
    visit(node.left, r | point, b);
    visit(node.right, r, b | point);
  }
  visit(tree, red, blue);
  ensure(output.length === tree.size, "Wrong leaf count");
  return output;
}

function replayProfile(source) {
  const { tree, red, blue } = parseSourceTree(source);
  const leaves = collectedLeaves(tree, red, blue);
  const rows = [];
  for (let index = 0; index < leaves.length; index++) {
    let active = [advance(...leaves[index], 4)].filter(([r,b]) => (r & b) === 0n);
    const counts = [active.length];
    let phase = 0;
    while (active.length && phase < 6) {
      phase++;
      const next = [];
      for (const [r,b] of active) {
        const point = choosePoint(r,b);
        for (const [nr,nb] of [[r | point,b],[r,b | point]]) {
          const [rr,bb] = advance(nr,nb,phase === 6 ? 7 : 2);
          if ((rr & bb) === 0n) next.push([rr,bb]);
        }
      }
      active = next;
      counts.push(active.length);
    }
    rows.push({ index, closed: active.length === 0, phase, counts });
  }
  ensure(rows.every(row => row.closed), "A source leaf remains open");
  return {
    source_theorem: "closed4",
    source_binary_nodes: tree.size * 2 - 1,
    source_leaves: tree.size,
    checked_leaves: rows.length,
    blue_progressions: blueProgressions.length,
    red_differences: 108,
    actual_rounds: [4,2,2,2,2,2,7],
    phase_histogram: Object.fromEntries([0,1,2,3,4,5,6].map(phase =>
      [phase, rows.filter(row => row.phase === phase).length])),
    status: "ORDINARY_REPLAY_KERNEL_PROBES_PENDING",
    rows
  };
}

if (typeof module !== "undefined" && require.main === module) {
  const fs = require("node:fs");
  const crypto = require("node:crypto");
  const bytes = fs.readFileSync(process.argv[2]);
  const sourceBlob = crypto.createHash("sha1")
    .update(Buffer.from("blob " + bytes.length + "\0")).update(bytes).digest("hex");
  ensure(sourceBlob === "3fad193facd5772089fb5b3c594311c0370a845c", "Wrong original H3 Git blob");
  const result = replayProfile(bytes.toString("utf8"));
  result.source_blob = sourceBlob;
  result.source_sha256 = crypto.createHash("sha256").update(bytes).digest("hex");
  console.log(JSON.stringify(result));
}
