"use strict";
// Repair only the two elaboration faults observed in the original 47669464782
// stock verdict. Explicit application keeps Lean's automatic proof field open
// until the encoded state, complete cursor and concrete child list are supplied.
const fs = require("node:fs");
const crypto = require("node:crypto");
const [input, output, expected, target] = process.argv.slice(2);
const blob = s => crypto.createHash("sha1").update("blob "+Buffer.byteLength(s)+"\0"+s).digest("hex");
const source=fs.readFileSync(input,"utf8");
if(blob(source)!==expected)throw Error("Unexpected source blob");
function defer(source){const pattern=/^private abbrev (packedCut|cut|D) \(code : ℕ\) := (packetCut|C) \(unpackState code\)$/gm;const matches=[...source.matchAll(pattern)];if(matches.length!==1)throw Error("expected exactly one partial checkpoint constructor");source=source.replace(pattern,"private abbrev $1 (code : ℕ) := @$2 (unpackState code)");const unneeded="  · intro j U hu\n    dsimp only\n    intro hj hlo hhi hmod\n";if(source.includes(unneeded))source=source.replace(unneeded,"  · intro j U hu hj hlo hhi hmod\n");return source;}
const result=defer(source);
if(blob(result)!==target)throw Error("Wrong corrected source");
fs.writeFileSync(output,result);
