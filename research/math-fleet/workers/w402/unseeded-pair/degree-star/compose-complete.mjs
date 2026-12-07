export function compose(original, subcubic, named, tail) {
  const imported=original.match(/^import OMAReductions\.[^\n]+$/m);
  if(!imported) throw Error("missing upstream prerequisite");
  const clean=s=>s.split("\n").filter(x=>!x.startsWith("#print axioms ")).join("\n").trim();
  const strip=s=>clean(s).split("\n").filter(x=>!x.startsWith("import ")).join("\n").trim();
  return imported[0]+"\n"+clean(subcubic)+"\n\n"+named.map(strip).join("\n\n")+"\n\n"+clean(tail)+"\n";
}
