import {readFileSync, writeFileSync, mkdirSync} from "node:fs";
import {dirname, join} from "node:path";
import {createHash} from "node:crypto";

function renderArm(original, arm, parentModule, targetNamespace) {
  function interval(text, start, finish) {
    const left = text.indexOf(start);
    const right = text.indexOf(finish, left + start.length);
    if (left < 0 || right < 0) throw Error("Missing source boundary " + start);
    return [left, right];
  }
  function trimWords(text, before, after) {
    let pos = 0;
    function skip() {
      while (/\s/.test(text[pos] ?? "")) pos++;
    }
    function visit(index, stride) {
      skip();
      const start = pos;
      if (text.startsWith("(W ", pos)) {
        pos = text.indexOf(")", pos) + 1;
        if (pos <= start) throw Error("Unclosed packet word");
        const keep = index * 512 <= after + 1 && (index + 1) * 512 >= before;
        return keep ? text.slice(start, pos) : "(W 0)";
      }
      if (!text.startsWith("(B ", pos)) throw Error("Unexpected packet node");
      pos += 3;
      const evens = visit(index, 2 * stride);
      const odds = visit(index + stride, 2 * stride);
      skip();
      if (text[pos++] !== ")") throw Error("Unclosed packet branch");
      return "(B " + evens + " " + odds + ")";
    }
    const words = visit(0, 1);
    return {words, consumed: pos};
  }
  function list(text, start) {
    if (text[start] !== "[") throw Error("Expected cut list");
    let depth = 1, first = start + 1;
    const entries = [];
    for (let i = first; i < text.length; i++) {
      if (text[i] === "[") depth++;
      if (text[i] === "]") depth--;
      if (depth === 1 && text[i] === "," || depth === 0) {
        const entry = text.slice(first, i).trim();
        if (entry.length) entries.push(entry);
        first = i + 1;
        if (!depth) return {entries, end: i + 1};
      }
    }
    throw Error("Unclosed cut list");
  }
  function cutIndex(expr) {
    if (expr === "firstZeroCut") return 0;
    const match = expr.match(/^(?:zeroCut |mixedCut |checked)(\d+)/);
    if (!match) throw Error("Unidentified cut " + expr);
    return Number(match[1]);
  }
  let text = original.replace(/^import OMAReductions\.[^\n]+/, "import " + parentModule)
    .replace("-- Credit: @tharunekam integrated and checked the finite certificate.",
             "-- Credit: @tharunekam integrated the original finite certificate and this typed subtree.");
  const [unused, next] = interval(text, "/- State-dependent certificate for the zero-three descendants of 43 to 61.",
                                  "/- Recover the cutoff after the requested number of eligible successors.");
  text = text.slice(0, unused) + text.slice(next);
  const upperName = "namespace MathFleet.W114.Branch47Upper";
  if (!arm.top_level_cuts.includes(0)) {
    const [start, end] = interval(text, "namespace MathFleet.W406.SplitFirstCut", upperName);
    text = text.slice(0, start) + text.slice(end);
  }
  const packetAt = text.indexOf("def packet : Packet :=", text.indexOf("namespace MathFleet.W114.Branch47Data"));
  const first = text.indexOf("(B ", packetAt);
  const cuts = trimWords(text.slice(first), Math.floor(arm.before[0] / 8), Math.floor(arm.after[0] / 8));
  const second = text.indexOf("(B ", first + cuts.consumed);
  const prices = trimWords(text.slice(second), arm.before[1], arm.after[1]);
  text = text.slice(0, first) + cuts.words + text.slice(first + cuts.consumed, second) +
    prices.words + text.slice(second + prices.consumed);
  const upper = text.indexOf(upperName);
  const [encodedAt, encodedEnd] = interval(text, "private def encoded : Array ℕ := #[", "]\n");
  if (encodedAt < upper) throw Error("Wrong cut-state dictionary");
  const valuesAt = text.indexOf("#[", encodedAt) + 2;
  const values = text.slice(valuesAt, encodedEnd).split(",");
  if (values.length !== 479) throw Error("Unexpected original cut count");
  const [lo, hi] = arm.existing_cut_inclusive_range;
  const keep = i => lo <= i && i <= hi;
  text = text.slice(0, valuesAt) + values.map((v, i) => keep(i) ? v : "0").join(",") + text.slice(encodedEnd);
  const cutBegin = text.indexOf("private def firstZeroCut", upper);
  const factBegin = text.indexOf("private def checked16", cutBegin);
  const oldMain = text.indexOf("theorem closed_45_47_", factBegin);
  if (cutBegin < 0 || factBegin < cutBegin || oldMain < factBegin) throw Error("Missing original typed cuts");
  const raw = text.slice(factBegin, oldMain);
  const heads = [...raw.matchAll(/^private def checked(\d+)\s*:=/gm)];
  const defs = new Map(heads.map((h, k) => [Number(h[1]), raw.slice(h.index, heads[k+1]?.index ?? raw.length).trim()]));
  const root = defs.get(478);
  const zero = list(root, root.indexOf("["));
  const pos = list(root, root.indexOf("[", zero.end));
  const children = new Set(arm.top_level_cuts);
  const zeros = zero.entries.filter(expr => children.has(cutIndex(expr)));
  const positives = pos.entries.filter(expr => children.has(cutIndex(expr)));
  if (zeros.length + positives.length !== children.size) throw Error("A direct cut is missing");
  const selected = [...defs.entries()].filter(([i]) => keep(i));
  const firstZero = children.has(0) ? text.slice(cutBegin, factBegin) : "";
  const selectedText = selected.map(([,v]) => v).join("\n\n");
  const rootProof = [...zeros, ...positives].join(" ") + " " + selectedText;
  for (const match of rootProof.matchAll(/\bchecked(\d+)\b/g)) {
    if (!keep(Number(match[1]))) throw Error("Cross-arm checked dependency " + match[1]);
  }
  const allIds = [...rootProof.matchAll(/\b(?:zeroCut|mixedCut)\s+(\d+)/g)].map(m => Number(m[1]));
  if (firstZero) allIds.push(0);
  allIds.sort((a,b) => a-b);
  if (allIds.length !== hi-lo+1 || allIds.some((n,i) => n !== lo+i)) throw Error("Incomplete arm cut inventory");
  const state = arm.state, factors = state.X.join(",");
  const stateArgs = [state.level,state.b,state.c,state.D].join(" ");
  const position = v => "⟨" + v.map(n => n === -1 ? "endIndex" : n).join(", ") + "⟩";
  const result = [
    text.slice(0, cutBegin).trimEnd(), "", firstZero.trimEnd(), selectedText, "",
    "/- The cursor range and typed cuts of the original prime-" + state.b + " subtree. -/",
    "private def arm : M :=",
    "  ⟨⟨" + [state.level,state.b,state.c,state.D,"["+factors+"]"].join(", ") + "⟩,",
    "   [" + zeros.join(", ") + "], [" + positives.join(", ") + "], " + arm.prior + ",",
    "   " + position(arm.before) + ", " + position(arm.after) + "⟩", "",
    "set_option maxRecDepth 32768 in", "set_option maxHeartbeats 10000000 in",
    "private def armCut : PositiveCut := arm.cut (by decide +kernel)", "",
    "theorem witness" + state.b + " : MathFleet.W114.HasWitness " + stateArgs + " {" + factors + "} := by",
    "  apply MathFleet.W114.derives_hasWitness", "  have h := armCut.proof",
    "  change MathFleet.W114.Derives " + stateArgs + " ([" + factors + "] : List ℕ).toFinset at h",
    "  have e : ([" + factors + "] : List ℕ).toFinset = ({" + factors + "} : Finset ℕ) := by decide",
    "  exact e ▸ h", "", "end MathFleet.W114.Branch47Upper", "",
    "theorem OMA.solution : " + targetNamespace + ".H" + arm.child + " := by",
    "  change MathFleet.W114.HasWitness " + stateArgs + " {" + factors + "}",
    "  exact MathFleet.W114.Branch47Upper.witness" + state.b, "",
  ].join("\n");
  return result;
}

if (process.argv.length !== 6) throw Error("Expected original source, cursor JSON, reduction and output directory");
const [sourcePath, cursorPath, reductionPath, output] = process.argv.slice(2);
const source = readFileSync(sourcePath);
const hash = createHash("sha1").update("blob " + source.length + "\0").update(source).digest("hex");
if (hash !== "1b3985e50498631e397e37f39416d84b1b78d6ef") throw Error("Wrong original complete candidate");
const reduction = readFileSync(reductionPath, "utf8");
const namespace = reduction.match(/^namespace (OMA\.R_[^\n]+)$/m)[1];
const module = "OMAReductions." + namespace.slice(4);
const stem = reductionPath.split(/[\\/]/).at(-1).replace(/\.lean$/, "");
for (const arm of JSON.parse(readFileSync(cursorPath, "utf8")).branches) {
  const destination = join(output, "proofs", stem + ".H" + arm.child + ".lean");
  mkdirSync(dirname(destination), {recursive:true});
  writeFileSync(destination, renderArm(source.toString("utf8"), arm, module, namespace));
}
