import {createHash} from "node:crypto";
import {execFileSync} from "node:child_process";
import {mkdtempSync, readFileSync, rmSync, writeFileSync} from "node:fs";
import {tmpdir} from "node:os";
import {join, resolve} from "node:path";

const [inputDirectory, output] = process.argv.slice(2);
const inputs = resolve(inputDirectory);
function readGitBlob(name, expected) {
  const bytes = readFileSync(join(inputs, name));
  const actual = createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
  if (actual !== expected) throw Error("Pinned input changed: " + name);
  return bytes.toString("utf8");
}
const fixture = JSON.parse(readGitBlob("fixture.json", "e162822112ab0fdbd33f63186889384d7b800bb1"));
const template = readGitBlob("emit-66.mjs", "be59212157f166e50d7d5391401bcdb3d03cbfc4");
const population = mask => BigInt(mask).toString(2).replaceAll("0", "").length;
const heads = [23,43,29,19,47];
const tail = fixture.masks.filter(m => !heads.includes(m.m))
  .sort((a,b) => population(a.mask)/a.m - population(b.mask)/b.m || a.m-b.m)
  .map(m => m.m);
const tailDefinition = "const tail=[" + tail.join(",") + "],patterns=";
const generator = template
  .replace("wm=[23,43,29,19,59]", "wm=[23,43,29,19,47]")
  .replace(/const tail=\[[0-9,]+\],patterns=/, tailDefinition)
  .replace("Conductor bitsets leave 191 positive indices and 66 of these use literal witnesses.",
    "A five-prime wheel and conductor bitsets isolate the 66 literal witness rows.");
if (!generator.includes("wm=[23,43,29,19,47]") || !generator.includes(tailDefinition)) {
  throw Error("Pinned generator layout was not recognized");
}
const scratch = mkdtempSync(join(tmpdir(), "sierpinski-wheel47-"));
try {
  const path = join(scratch, "generate.mjs");
  writeFileSync(path, generator);
  execFileSync(process.execPath, [path, inputs, resolve(output)], {stdio: "inherit"});
} finally {
  rmSync(scratch, {recursive: true, force: true});
}
