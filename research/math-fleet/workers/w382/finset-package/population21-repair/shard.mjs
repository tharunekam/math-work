import {createHash} from "node:crypto";
import {mkdirSync,readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";

function splitProof(source) {
  const lines = source.split("\n");
  function at(line) {
    const index = lines.indexOf(line);
    if (index === -1) throw Error("Missing exact source marker " + line);
    return index;
  }
  const body = (a, b) => lines.slice(a,b).join("\n").trim();
  const modules = {};
  function add(name, dependencies, content, exports) {
    const imports = dependencies.map(dep => "import " + dep).join("\n");
    const audits = exports.map(decl => "#print axioms " + decl).join("\n");
    modules[name] = imports + "\n\nnamespace OMA.Erdos142P21\n\n" + content.trim() +
      "\n\n" + audits + "\nend OMA.Erdos142P21\n";
  }
  const first = at("namespace FourTermInterval");
  const truth = at("namespace Erdos142Interval90.TruthColumns");
  const geometry = at("namespace Erdos142Interval90.TwoBlockCensus");
  const oracle = at("namespace FourTermInterval.MaskCapacity");
  const final = at("namespace Erdos142Interval90.WholeRight21");
  const whole = "Erdos142Interval90.WholeRight21";
  const ranks = [8,9,10,11,12,13,14];
  const enabled = "set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\n";
  const rightOK = at("def rightOK := ImplicitNineteen.good ShortCapacity.cap");
  const intro = body(final,rightOK + 1) + "\nend " + whole;
  add("H1Physical",["Std"],body(first,truth),["FourTermInterval.ForwardCap44.all","Erdos142Interval90.ImplicitTwelve.supported"]);
  add("H1Masks",["H1Physical"],body(truth,geometry),["Erdos142Interval90.TruthColumns.valid_member"]);
  add("H1Left",["H1Masks"],body(geometry,oracle),["Erdos142Interval90.PhysicalTailPool.family_contains","Erdos142Interval90.LeftTwentyOne.covers"]);
  add("H1Right",["H1Masks"],body(oracle,final),["Erdos142Interval90.ShortCapacity.upper","Erdos142Interval90.ImplicitNineteen.good_sound"]);
  add("H1Test",["H1Left","H1Right"],intro,[]);
  const opens = "namespace " + whole + "\nopen FourTermInterval Erdos142Interval90.LeftTwentyOne\n\n";
  const pilot = "theorem sample : [20275356308366,30938346949419,31007049648939].all rightOK = true := by decide +kernel";
  add("H1Pilot",["H1Test"],opens + enabled + pilot + "\nend " + whole,[whole + ".sample"]);
  for (const k of ranks) {
    const declaration = "private theorem rank" + k + " : checkRank rightOK " + k + " = true := by decide +kernel";
    const i = at(declaration);
    if (body(i-2,i) + "\n" !== enabled) throw Error("Changed rank options: " + k);
    add("H1Rank"+k,["H1Test"],opens + enabled + declaration.slice("private ".length) + "\nend " + whole,[whole + ".rank"+k]);
  }
  const joinStart = lines.findIndex(line => line.startsWith("theorem all_ranks (k"));
  const opposite = lines.findIndex(line => line.startsWith("theorem opposite21 {s"));
  const end = lines.indexOf("end FourTermInterval",opposite);
  if (!(rightOK < joinStart && joinStart < opposite && opposite < end)) throw Error("Join source order");
  add("H1Join",ranks.map(k => "H1Rank"+k),opens + body(joinStart,end+1),["FourTermInterval.opposite21"]);
  return modules;
}

const [file, out] = process.argv.slice(2);
const bytes = readFileSync(file);
if (createHash("sha256").update(bytes).digest("hex") !== JSON.parse(readFileSync(new URL("./manifest.json",import.meta.url),"utf8")).sha256) throw Error("Changed canonical H1 source");
mkdirSync(out,{recursive:true});
for (const [name, code] of Object.entries(splitProof(bytes.toString("utf8")))) writeFileSync(join(out,name+".lean"),code);
