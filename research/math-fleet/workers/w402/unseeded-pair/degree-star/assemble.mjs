export function assemble(baseline, inputs) {
  const marker="namespace W402.MemoData";
  const split=baseline.indexOf(marker);
  if(split<0||baseline.indexOf(marker,split+1)>=0)throw Error("ambiguous original graph checker");
  const original=baseline.slice(0,split).replace(/^import OMAReductions\.[^\n]+\n/m, "");
  const sections=inputs.map(source=>source.split("\n").filter(line=>!line.startsWith("import ")).join("\n").trim());
  return "import Mathlib.Combinatorics.SimpleGraph.DegreeSum\n"+original+sections.join("\n\n")+"\n";
}
