/* Split source-bound packet checks into individual Lean declarations.
   Usage: node split_packets.cjs ORIGINAL.lean OUTPUT.lean RECEIPT.json
*/
"use strict";

const packetStartSource = [
  "private def packetStart : Nat → Nat → (Nat × Nat) → (Nat × Nat)",
  "  | 0, _, s => s",
  "  | fuel + 1, path, s =>",
  "    if path == 1 then s else",
  "    let point := Nat.land (Nat.shiftRight path 1) 255",
  "    let mark := Nat.shiftLeft 1 point",
  "    let next := if path.testBit 0 then (s.1, Nat.lor s.2 mark)",
  "                else (Nat.lor s.1 mark, s.2)",
  "    packetStart fuel (Nat.shiftRight path 9) next",
  ""
].join("\n");

function ensure(condition, message) {
  if (!condition) throw new Error(message);
}

function encodePath(path) {
  let code = 1n;
  for (let i = path.length - 1; i >= 0; i--) {
    const [point, blue] = path[i];
    code = (code << 9n) | (BigInt(point) << 1n) | BigInt(blue);
  }
  return code;
}

function walkPath(code, red, blue) {
  for (let fuel = 64; fuel > 0; fuel--) {
    if (code === 1n) return [red, blue];
    const point = (code >> 1n) & 255n;
    const mark = 1n << point;
    if (code & 1n) blue |= mark;
    else red |= mark;
    code >>= 9n;
  }
  throw new Error("Path exceeds the Lean fuel");
}

function splitPackets(source) {
  ensure(!source.includes("private def packetStart"), "Already transformed");
  const originalCalls = [...source.matchAll(/\(chunk (\d+) (0x[0-9a-f]+)\)/g)]
    .map(match => [Number(match[1]), match[2]]);
  const rows = [];
  const cases = [];
  const closedPattern = /set_option maxHeartbeats 0 in\n(private theorem closed(\d+) : ClosedState 218 \(red\2, blue\2\) :=)\n([\s\S]*?)(?=\n\nprivate theorem goal\2\b)/g;
  const candidate = source.replace(closedPattern, (whole, header, indexText, proof) => {
    const index = Number(indexText);
    const redMatch = new RegExp("(?:private )?def red" + index + " : Nat := (0x[0-9a-f]+)").exec(source);
    const blueMatch = new RegExp("(?:private )?def blue" + index + " : Nat := (0x[0-9a-f]+)").exec(source);
    ensure(redMatch && blueMatch, "Missing seed colors");
    const rootRed = BigInt(redMatch[1]), rootBlue = BigInt(blueMatch[1]);
    const tokenPattern = /0x[0-9a-f]+|[0-9]+|br|chunk|[()]/g;
    ensure(proof.replace(tokenPattern, "").trim() === "", "Unexpected proof syntax");
    const tokens = proof.match(tokenPattern);
    let position = 0, packetIndex = 0, branchCount = 0;
    const declarations = [];
    function parse(path, red, blue) {
      ensure(tokens[position++] === "(", "Missing opening parenthesis");
      const constructor = tokens[position++];
      let expression;
      if (constructor === "br") {
        const point = Number(tokens[position++]);
        ensure(point < 218, "Invalid branch point");
        branchCount++;
        const mark = 1n << BigInt(point);
        const left = parse([...path, [point, 0]], red | mark, blue);
        const right = parse([...path, [point, 1]], red, blue | mark);
        expression = "(br " + point + "\n" + left + "\n" + right + ")";
      } else {
        ensure(constructor === "chunk", "Unknown proof constructor");
        const fuel = Number(tokens[position++]), tape = tokens[position++];
        const name = "packet" + index + "_" + packetIndex++;
        const code = encodePath(path);
        const [actualRed, actualBlue] = walkPath(code, rootRed, rootBlue);
        ensure(actualRed === red && actualBlue === blue, "Wrong encoded initial state");
        ensure(path.length < 64, "Excessive path depth");
        declarations.push("private theorem " + name + " : FromSeed" + index + " 0x" +
          code.toString(16) + " :=\n  chunk " + fuel + " " + tape);
        rows.push({ case: index, name, fuel, tape, path_code: "0x" + code.toString(16),
          depth: path.length, red: "0x" + red.toString(16), blue: "0x" + blue.toString(16) });
        expression = name;
      }
      ensure(tokens[position++] === ")", "Missing closing parenthesis");
      return expression;
    }
    const body = parse([], rootRed, rootBlue);
    ensure(position === tokens.length, "Unconsumed proof syntax");
    cases.push({ case: index, original_branches: branchCount, packets: packetIndex });
    return [
      "section",
      "set_option maxHeartbeats 0",
      "",
      "private abbrev FromSeed" + index + " (path : Nat) : Prop :=",
      "  ClosedState 218 (packetStart 64 path (red" + index + ", blue" + index + "))",
      "",
      declarations.join("\n\n"),
      "",
      header,
      body,
      "end"
    ].join("\n");
  });
  ensure(rows.length === originalCalls.length, "A packet was missed");
  ensure(JSON.stringify(rows.map(row => [row.fuel, row.tape])) === JSON.stringify(originalCalls),
    "A packet tape or fuel changed");
  ensure(cases.length === [...source.matchAll(/private theorem closed\d+\b/g)].length,
    "A source case was missed");
  const marker = "\ndef red0 : Nat";
  ensure(candidate.split(marker).length === 2, "Ambiguous helper insertion");
  const output = candidate.replace(marker, "\n" + packetStartSource + marker);
  return { output, cases, rows };
}

function verifyReverse(original, result) {
  let recovered = result.output.replace("\n" + packetStartSource + "\ndef red0 : Nat",
    "\ndef red0 : Nat");
  let count = 0;
  recovered = recovered.replace(
    /section\nset_option maxHeartbeats 0\n\nprivate abbrev FromSeed(\d+) \(path : Nat\) : Prop :=\n  ClosedState 218 \(packetStart 64 path \(red\1, blue\1\)\)\n\n[\s\S]*?(private theorem closed\1 : ClosedState 218 \(red\1, blue\1\) :=)\n([\s\S]*?)\nend(?=\n\nprivate theorem goal\1\b)/g,
    (whole, indexText, header, body) => {
      const entries = result.rows.filter(row => row.case === Number(indexText));
      const lookup = new Map(entries.map(row => [row.name,
        "(chunk " + row.fuel + " " + row.tape + ")"]));
      const expanded = body.replace(/\bpacket\d+_\d+\b/g, name => {
        ensure(lookup.has(name), "Unknown packet reference");
        return lookup.get(name);
      });
      count++;
      return "set_option maxHeartbeats 0 in\n" + header + "\n" + expanded;
    });
  ensure(count === result.cases.length, "Missing reversed case");
  ensure(recovered === original, "Original source did not reconstruct byte for byte");
}

if (typeof module !== "undefined" && require.main === module) {
  const fs = require("node:fs");
  const crypto = require("node:crypto");
  const input = fs.readFileSync(process.argv[2]);
  const sourceBlob = crypto.createHash("sha1")
    .update(Buffer.from("blob " + input.length + "\0")).update(input).digest("hex");
  const known = [
    "a61d19d6e183b2cb7f3edfce18b7bf60e80e2e4b",
    "5c3a50dde27f299b33d47486f472affe1c3ed9ed",
    "3fad193facd5772089fb5b3c594311c0370a845c",
    "6314d39c4b26f5d8978b5654046f06e3876430f0"
  ];
  ensure(known.includes(sourceBlob), "Unexpected original source blob");
  const result = splitPackets(input.toString("utf8"));
  verifyReverse(input.toString("utf8"), result);
  const bytes = Buffer.from(result.output);
  ensure(bytes.length <= 524288, "Submission source exceeds 524288 bytes");
  fs.writeFileSync(process.argv[3], bytes);
  const receipt = {
    status: "EXACT_SOURCE_REFACTOR_AWAITING_LEAN",
    source_blob: sourceBlob,
    source_sha256: crypto.createHash("sha256").update(input).digest("hex"),
    candidate_sha256: crypto.createHash("sha256").update(bytes).digest("hex"),
    candidate_bytes: bytes.length,
    original_reconstructed_byte_for_byte: true,
    cases: result.cases,
    rows: result.rows.map(({tape, ...row}) => ({
      ...row, tape_sha256: crypto.createHash("sha256").update(tape).digest("hex")
    }))
  };
  fs.writeFileSync(process.argv[4], JSON.stringify(receipt, null, 2) + "\n");
}
