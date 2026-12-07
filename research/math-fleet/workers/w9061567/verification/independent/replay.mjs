import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const expectedDigest = "7a9c45637131bc742a0e689c02e48b402ef644356270a64e6d8c13882ed2a79f";
const firstDerived = 3539;
const emptyRow = 6179;
const pins = [
  [6, 7, 8, 1], [7, 8, 9, 1], [5, 6, 7, 0], [8, 9, 10, 0],
  [2, 3, 4, 0], [11, 12, 13, 1], [7, 8, 10, 0], [4, 5, 6, 1],
];

function requireCheck(test, message) {
  if (!test) throw new Error(message);
}

// Read the arrays from the published Lean source, independently of the solver or its manifest.
function readArrays(source, name, blockSize) {
  const pattern = new RegExp("^def " + name + "(\\d+) : Array Nat := #\\[([^\\]]*)\\]$", "gm");
  const blocks = [];
  for (const [, index, encoded] of source.matchAll(pattern)) {
    requireCheck(Number(index) === blocks.length, "Missing or reordered " + name + " block");
    blocks.push(encoded.split(",").filter(Boolean).map(BigInt));
  }
  requireCheck(blocks.length > 0, "Missing array " + name);
  for (const [index, block] of blocks.entries()) {
    const isLast = index === blocks.length - 1;
    requireCheck(block.length > 0 && block.length <= blockSize, "Invalid block length");
    requireCheck(isLast || block.length === blockSize, "Incomplete interior block");
  }
  return blocks.flat();
}

function unpack(value, width, maxLength) {
  const shift = BigInt(width);
  const mask = (1n << shift) - 1n;
  const entries = [];
  while (value > 1n && entries.length < maxLength) {
    entries.push(Number(value & mask));
    value >>= shift;
  }
  requireCheck(value === 1n, "Invalid packed word or missing terminator");
  return entries;
}

function increasingTuples(length, start, tuple, action) {
  if (tuple.length === length) {
    action(...tuple);
    return;
  }
  for (let x = start; x < 16; x++) {
    increasingTuples(length, x + 1, [...tuple, x], action);
  }
}

// A literal is twice its physical atom plus the requested truth value.
function legalClauses() {
  const rows = new Map();
  const color = (a, b, c, value) => 2 * (256 * a + 16 * b + c) + value;
  const auxiliary = (tag, a, b, value) => 2 * (4096 + 256 * tag + 16 * a + b) + value;
  const add = (kind, ...row) => rows.set(row.join(","), kind);
  pins.forEach(pin => add("unit", color(...pin)));
  increasingTuples(2, 0, [], (a, b) => {
    add("joined44", auxiliary(3, a, b, 0), auxiliary(2, a, b, 0));
    add("joined35", auxiliary(1, a, b, 0), auxiliary(4, a, b, 0));
  });
  increasingTuples(3, 0, [], (a, b, c) => {
    add("end3True", color(a, b, c, 0), auxiliary(1, a, c, 1));
  });
  increasingTuples(4, 0, [], (a, b, c, d) => {
    add("end4True", color(a, b, c, 0), color(b, c, d, 0), auxiliary(3, a, d, 1));
    add("end4False", color(a, b, c, 1), color(b, c, d, 1), auxiliary(2, a, d, 1));
    const triples = [[a, b, c], [a, b, d], [a, c, d], [b, c, d]];
    for (let skip = 0; skip < 4; skip++) {
      const [left, middle, right] = triples.filter((_, i) => i !== skip);
      for (const value of [0, 1]) {
        add("packet", color(...left, 1 - value), color(...middle, value), color(...right, 1 - value));
      }
    }
  });
  increasingTuples(5, 0, [], (a, b, c, d, e) => {
    add("noTrue5", color(a, b, c, 0), color(b, c, d, 0), color(c, d, e, 0));
    add("end5False", color(a, b, c, 1), color(b, c, d, 1), color(c, d, e, 1), auxiliary(4, a, e, 1));
  });
  increasingTuples(6, 0, [], (a, b, c, d, e, f) => {
    add("noFalse6", color(a, b, c, 1), color(b, c, d, 1), color(c, d, e, 1), color(d, e, f, 1));
  });
  return rows;
}

function validateSources(source, rows) {
  const numbers = source.match(/^def physical : Array Nat := #\[([\d,]+)\]$/m);
  requireCheck(numbers !== null, "Missing physical atom mapping");
  const physical = numbers[1].split(",").map(Number);
  requireCheck(new Set(physical).size === physical.length, "Repeated geometric atom");
  const legal = legalClauses();
  const counts = {};
  for (let i = 0; i < firstDerived; i++) {
    const clause = rows[i].map(literal => {
      const atom = physical[Math.floor(literal / 2)];
      requireCheck(atom !== undefined, "Unknown geometric atom in row " + i);
      return 2 * atom + literal % 2;
    });
    const kind = legal.get(clause.join(","));
    requireCheck(kind !== undefined, "Invalid geometric clause at source " + i);
    counts[kind] = (counts[kind] ?? 0) + 1;
  }
  return { atom_count: physical.length, source_counts: counts };
}

function expandHint(token, depth, dictionary, output) {
  if (token < emptyRow || depth === 0) {
    output.push(token);
    return;
  }
  const index = token - emptyRow;
  const packed = dictionary[Math.floor(index / 16)];
  requireCheck(packed !== undefined, "Missing hint pair");
  const pair = packed >> BigInt(28 * (index % 16));
  expandHint(Number(pair & 16383n), depth - 1, dictionary, output);
  expandHint(Number((pair >> 14n) & 16383n), depth - 1, dictionary, output);
}

function replay(source) {
  const rows = readArrays(source, "lit", 128).map(x => unpack(x, 11, 42));
  const reasons = readArrays(source, "reason", 128);
  const dictionary = readArrays(source, "pair", 64);
  requireCheck(rows.length === emptyRow + 1, "Incorrect clause count");
  requireCheck(rows[emptyRow].length === 0, "The last clause must be empty");
  requireCheck(reasons.length === rows.length - firstDerived, "Missing learned rows");
  const sources = validateSources(source, rows);
  let consumed = 0;
  let longest = 0;
  for (let i = firstDerived; i <= emptyRow; i++) {
    const hints = [];
    for (const token of unpack(reasons[i - firstDerived], 14, 77)) {
      expandHint(token, 6, dictionary, hints);
    }
    longest = Math.max(longest, hints.length);
    const falseLiterals = new Set(rows[i]);
    let conflict = false;
    for (const j of hints) {
      consumed++;
      requireCheck(j < i, "Non-earlier hint for learned row " + i);
      const remaining = rows[j].filter(literal => !falseLiterals.has(literal));
      if (remaining.length === 0) {
        conflict = true;
        break;
      }
      requireCheck(remaining.length === 1, "Nonunit hint " + j + " for row " + i);
      falseLiterals.add(remaining[0] ^ 1);
    }
    requireCheck(conflict, "No contradiction for learned row " + i);
  }
  return { ...sources, source_rules: firstDerived, learned_rows: reasons.length,
    hint_references_consumed: consumed, longest_hint_stream: longest, final_row: emptyRow,
    final_clause: rows[emptyRow], pin_order: pins };
}

const bytes = readFileSync(process.argv[2]);
const digest = createHash("sha256").update(bytes).digest("hex");
requireCheck(digest === expectedDigest, "The proof file has a different digest");
console.log(JSON.stringify({ sha256: digest, bytes: bytes.length, ...replay(bytes.toString("utf8")) }, null, 2));
