import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

/** Preserve the authenticated W632 traversal. A lower bound skips a branch only when
 * its smallest possible vector is already at least as large as the current best. */
export function originalCensus(path) {
  const bytes=readFileSync(path);
  const sha=createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
  if(sha!=="142afa1a4321b48c4c8416ea3bedc087cf9ecc78")throw Error("different original enumeration");
  const prefix=bytes.toString("utf8").split("function complete(blocks) {")[0].replace(/^import.*$/m,"");
  const original="    function order(rest, prefix) {\n";
  const bounded="    function order(rest, prefix) {\n      if (best !== null && groups[g].length >= 5 && rest.length >= 2) {\n        const fixed = [...tuple, ...prefix];\n        const pending = [rest, ...groups.slice(g + 1)];\n        const lower = inc.map(indices => {\n          let word = 0;\n          for (let j = 0; j < fixed.length; j++) if (indices.includes(fixed[j])) word |= 1 << j;\n          let offset = fixed.length;\n          for (const group of pending) {\n            let count = 0;\n            for (const row of group) if (indices.includes(row)) count++;\n            word |= ((1 << count) - 1) << offset;\n            offset += group.length;\n          }\n          return word;\n        }).sort((a,b) => a-b);\n        if (String.fromCharCode(...lower) >= best) return;\n      }\n";
  if(prefix.split(original).length!==2)throw Error("unexpected canonicalizer");
  return Function(prefix.replace(original,bounded)+"\nreturn {extensions,canonical};")();
}
