'use strict';

function requireCondition(condition, message) {
  if (!condition) throw new Error(message);
}

function parseCnf(text) {
  let header = null;
  const clauses = [];
  for (const raw of text.split(/\r?\n/)) {
    const line = raw.trim();
    if (!line || line.startsWith('c')) continue;
    if (line.startsWith('p ')) {
      requireCondition(header === null, 'duplicate CNF header');
      const fields = line.split(/\s+/);
      requireCondition(fields.length === 4 && fields[1] === 'cnf', 'invalid CNF header');
      header = { variables: Number(fields[2]), clauses: Number(fields[3]) };
      continue;
    }
    requireCondition(header !== null, 'CNF clause before header');
    const values = line.split(/\s+/).map(Number);
    requireCondition(values.pop() === 0, 'unterminated CNF clause');
    validateClause(values, header.variables);
    clauses.push(values);
  }
  requireCondition(header !== null, 'missing CNF header');
  requireCondition(Number.isInteger(header.variables) && header.variables >= 0, 'invalid variable count');
  requireCondition(Number.isInteger(header.clauses) && clauses.length === header.clauses, 'CNF clause count mismatch');
  return { variables: header.variables, clauses };
}

function validateClause(clause, variables) {
  const seen = new Set();
  for (const literal of clause) {
    requireCondition(Number.isInteger(literal) && literal !== 0 && Math.abs(literal) <= variables,
      'literal outside declared variable range');
    requireCondition(!seen.has(literal) && !seen.has(-literal), 'duplicate or complementary clause literal');
    seen.add(literal);
  }
}

function parseProof(text, variables) {
  const additions = [];
  for (const raw of text.split(/\r?\n/)) {
    const line = raw.trim();
    if (!line) continue;
    const values = line.split(/\s+/).map(Number);
    requireCondition(values.every(Number.isInteger), 'noninteger LRAT token');
    const id = values[0];
    const separator = values.indexOf(0, 1);
    requireCondition(separator >= 1 && values[values.length - 1] === 0, 'invalid LRAT separators');
    const clause = values.slice(1, separator);
    const hints = values.slice(separator + 1, -1);
    requireCondition(Number.isInteger(id) && id > 0, 'invalid LRAT clause ID');
    requireCondition(hints.length > 0 && hints.every(hint => hint > 0), 'expected positive RUP hints');
    validateClause(clause, variables);
    additions.push({ id, clause, hints });
  }
  return additions;
}

function checkRupProof(cnfText, proofText) {
  const formula = parseCnf(cnfText);
  const additions = parseProof(proofText, formula.variables);
  const database = new Map(formula.clauses.map((clause, index) => [index + 1, clause]));
  let previousId = formula.clauses.length;
  let hintCount = 0;
  let unitCount = 0;
  for (const addition of additions) {
    requireCondition(addition.id === previousId + 1, 'nonconsecutive learned clause ID');
    const assignment = new Int8Array(formula.variables + 1);
    for (const literal of addition.clause) assignment[Math.abs(literal)] = literal > 0 ? -1 : 1;
    let conflict = false;
    for (let position = 0; position < addition.hints.length; ++position) {
      ++hintCount;
      const clause = database.get(addition.hints[position]);
      requireCondition(clause !== undefined, 'unknown or forward RUP hint');
      let unknown = 0;
      let lastLiteral = 0;
      for (const literal of clause) {
        const value = assignment[Math.abs(literal)];
        requireCondition(value === 0 || value !== (literal > 0 ? 1 : -1), 'satisfied clause used as a RUP hint');
        if (value === 0) {
          ++unknown;
          lastLiteral = literal;
        }
      }
      if (unknown === 0) {
        requireCondition(position + 1 === addition.hints.length, 'hints following the conflict');
        conflict = true;
        break;
      }
      requireCondition(unknown === 1, 'RUP hint is neither unit nor conflicting');
      assignment[Math.abs(lastLiteral)] = lastLiteral > 0 ? 1 : -1;
      ++unitCount;
    }
    requireCondition(conflict, 'RUP addition lacks a final conflict');
    database.set(addition.id, addition.clause);
    previousId = addition.id;
  }
  requireCondition(additions.length > 0 && additions[additions.length - 1].clause.length === 0,
    'proof does not end in the empty clause');
  return {
    accepted: true,
    variables: formula.variables,
    initialClauses: formula.clauses.length,
    additions: additions.length,
    hints: hintCount,
    unitSteps: unitCount,
    finalClauseId: previousId
  };
}


function canonicalCubeFormula(n) {
  requireCondition(n === 4 || n === 5, 'expected one of the two recorded finite inputs');
  const vertices = 2 ** n;
  const edgeCount = n * 2 ** (n - 1);
  function edgeId(x, axis) {
    const lowMask = (1 << axis) - 1;
    return axis * 2 ** (n - 1) + (x & lowMask) + ((x >> (axis + 1)) << axis);
  }
  const faces = [];
  for (let i = 0; i < n; ++i) {
    for (let j = i + 1; j < n; ++j) {
      for (let x = 0; x < vertices; ++x) {
        if (x & ((1 << i) | (1 << j))) continue;
        faces.push({
          root: x,
          i,
          j,
          edges: [edgeId(x, i), edgeId(x, j), edgeId(x ^ (1 << i), j), edgeId(x ^ (1 << j), i)],
          corners: [x, x ^ (1 << i), x ^ (1 << j), x ^ (1 << i) ^ (1 << j)]
        });
      }
    }
  }
  const clauses = [];
  const incident = Array.from({ length: vertices }, () => []);
  faces.forEach((face, index) => {
    const flag = edgeCount + index + 1;
    for (let pattern = 0; pattern < 16; ++pattern) {
      let total = 0;
      for (let bit = 0; bit < 4; ++bit) total += (pattern >> bit) & 1;
      if (total === 2 || total === 4) {
        clauses.push(face.edges.map((e, position) => ((pattern >> position) & 1) ? -e - 1 : e + 1));
      }
    }
    for (const e of face.edges) clauses.push([-flag, -e - 1]);
    clauses.push([flag, ...face.edges.map(e => e + 1)]);
    for (const vertex of face.corners) incident[vertex].push(flag);
  });
  for (const row of incident) {
    for (let i = 0; i < row.length; ++i) {
      for (let j = i + 1; j < row.length; ++j) {
        for (let k = j + 1; k < row.length; ++k) clauses.push([-row[i], -row[j], -row[k]]);
      }
    }
  }
  const prescribed = [[0, 0, 1], [n === 4 ? 0 : 16, 2, 3]];
  for (const [root, i, j] of prescribed) {
    const index = faces.findIndex(face => face.root === root && face.i === i && face.j === j);
    requireCondition(index >= 0, 'prescribed cube face absent');
    clauses.push([edgeCount + index + 1]);
  }
  return { variables: edgeCount + faces.length, clauses };
}

function checkCubeCertificate(n, cnfText, proofText) {
  const expected = canonicalCubeFormula(n);
  const parsed = parseCnf(cnfText);
  requireCondition(JSON.stringify(expected) === JSON.stringify(parsed), 'CNF differs from the independently constructed cube encoding');
  return { dimension: n, canonicalCubeEncoding: true, ...checkRupProof(cnfText, proofText) };
}

if (typeof module !== 'undefined') module.exports = { parseCnf, parseProof, checkRupProof, canonicalCubeFormula, checkCubeCertificate };
if (typeof require !== 'undefined' && require.main === module) {
  const fs = require('node:fs');
  requireCondition(process.argv.length === 5, 'expected dimension, CNF path and LRAT path');
  const result = checkCubeCertificate(Number(process.argv[2]), fs.readFileSync(process.argv[3], 'utf8'),
    fs.readFileSync(process.argv[4], 'utf8'));
  console.log(JSON.stringify(result, null, 2));
}
