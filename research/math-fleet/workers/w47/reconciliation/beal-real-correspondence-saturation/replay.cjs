"use strict";
const fs = require("node:fs");
const crypto = require("node:crypto");
const paths = process.argv.slice(2);
if (paths.length !== 3) throw new Error("Expected core, norm and saturation source paths");
const sources = paths.map(path => fs.readFileSync(path, "utf8"));
const expected = ["6d2d0ad050ac48f340595dd717d2f382dd793d393af61851130ac66e4955e457","9acc1255642483be5b379ee18316845d53b8a8edd0f59a7ec780a768ba1f6f82","8245dc04013a9d999770bba57a6000be5b8d7a3f52b46a260ea575676a488f87"];
for (let index = 0; index < sources.length; index++) {
  const actual = crypto.createHash("sha256").update(sources[index], "utf8").digest("hex");
  if (actual !== expected[index]) throw new Error("Pinned source digest changed at argument " + index);
}
const replay = function replaySaturation(coreSource,normSource,saturationSource) {
 const names=["A","B","r","s","v","z₁","z₂"], key=exponents=>exponents.join(",");
 const zero=()=>new Map(), constant=n=>BigInt(n)===0n?zero():new Map([[key(names.map(()=>0)),BigInt(n)]]);
 const add=(a,b)=>{const c=new Map(a);for(const[k,v]of b){const t=(c.get(k)||0n)+v;if(t===0n)c.delete(k);else c.set(k,t)}return c};
 const neg=a=>new Map([...a].map(([k,v])=>[k,-v])), sub=(a,b)=>add(a,neg(b));
 const mul=(a,b)=>{const c=zero();for(const[ka,va]of a){const ea=ka.split(",").map(Number);for(const[kb,vb]of b){const eb=kb.split(",").map(Number);const k=key(ea.map((x,i)=>x+eb[i]));const t=(c.get(k)||0n)+va*vb;if(t===0n)c.delete(k);else c.set(k,t)}}return c};
 const pow=(a,n)=>{let p=constant(1);for(let i=0;i<n;i++)p=mul(p,a);return p};
 const env=Object.fromEntries(names.map((n,i)=>[n,new Map([[key(names.map((_,j)=>+(i===j))),1n]])]));
 const definitions={},sources=coreSource+"\n"+normSource+"\n"+saturationSource;
 for(const name of ["freyValue","correspondence","correspondenceLinearCoefficient","ordinateDenominator","denominatorConjugate","denominatorNormFactor","ordinateNumerator","saturatedCorrespondence"]){
  const m=sources.match(new RegExp("\\bdef "+name+" \\(([^:]+): R\\) : R :=\\n([\\s\\S]*?)(?=\\n\\n)"));
  if(!m)throw Error("definition not found "+name);definitions[name]={args:m[1].trim().split(/\s+/),body:m[2].trim()};
 }
 function evaluate(source,variables){
  const s=source.replace(/\((\d+) : [RK]\)/g,"$1");
  const tok=[...s.matchAll(/[\p{L}_][\p{L}\p{N}_]*|\d+|[-+*^()]/gu)].map(m=>m[0]);
  if(tok.join("")!==s.replace(/\s+/g,""))throw Error("unsupported syntax "+source);
  let pos=0;
  function atom(){const t=tok[pos++];if(t==="("){const a=sum();if(tok[pos++]!==")")throw Error("paren");return a}if(t==="-")return neg(atom());if(/^\d+$/.test(t))return constant(t);if(definitions[t]){const d=definitions[t],local={...variables};for(const n of d.args)local[n]=atom();return evaluate(d.body,local)}if(variables[t])return variables[t];throw Error("unknown token "+t)}
  function power(){let a=atom();while(tok[pos]==="^"){pos++;const n=Number(tok[pos++]);if(!Number.isInteger(n)||n<0||n>25)throw Error("bad power");a=pow(a,n)}return a}
  function product(){let a=power();while(tok[pos]==="*"){pos++;a=mul(a,power())}return a}
  function sum(){let a=product();while(tok[pos]==="+"||tok[pos]==="-"){const op=tok[pos++],b=product();a=op==="+"?add(a,b):sub(a,b)}return a}
  const a=sum();if(pos!==tok.length)throw Error("unconsumed "+tok.slice(pos).join(" "));return a;
 }
 const local={...env,z:env["z₁"]};
 local.square_root=evaluate("r ^ 2 - 5",local);local.relation=evaluate("correspondence A r s v z",local);
 const combinations=[...normSource.matchAll(/  linear_combination\n([\s\S]*?)(?=\n  exact|\n\n)/g)].map(m=>m[1].trim());
 if(combinations.length!==2)throw Error("expected two certificate expressions");
 const normLeft=evaluate("ordinateDenominator A r s v z * denominatorConjugate A r s v z - 4 * s ^ 5 * denominatorNormFactor A r s v",local);
 const normRight=evaluate(combinations[0],local);
 const weighted={...env,square_root:local.square_root};
 weighted.vieta=evaluate("4 * s ^ 2 * (z₁ + z₂) + correspondenceLinearCoefficient A r s v",weighted);
 const weightedLeft=evaluate("4 * (z₁ * ordinateDenominator A r s v z₁ - z₂ * ordinateDenominator A r s v z₂ - (1 + r) * s ^ 3 * (z₁ - z₂))",weighted);
 const weightedRight=evaluate(combinations[1],weighted);

 const boundary={...env,z:env["z₁"],square_root:evaluate("r ^ 2 - 5",env)};
 const boundaryChecks=[
  ["boundary_point_on_curve","(r * A) ^ 2 - freyValue A B 0","A ^ 2 * square_root"],
  ["boundary_correspondence_zero","correspondence A r 0 (r * A) z","-(A * z) * square_root"],
  ["boundary_denominator_zero","ordinateDenominator A r 0 (r * A) z","0"],
  ["boundary_numerator_value","ordinateNumerator A B r 0 (r * A) z - 2 * (r + 1) * (3 * B * z - 5 * A ^ 2)","-(r + 2) * A ^ 2 * square_root"],
  ["boundary_norm_factor_value","denominatorNormFactor A r 0 (r * A) - 2 * (5 - r) * A","3 * A * square_root"]
 ].map(([name,goal,certificate])=>({name,goal,certificate,residual_terms:sub(evaluate(goal,boundary),evaluate(certificate,boundary)).size}));

 const saturationEnvironment={...local,point:evaluate("v ^ 2 - freyValue A B s",local)};
 const saturationChecks=[
 ["saturated_relation_identity","(v + r * A) * correspondence A r s v z - s * saturatedCorrespondence A B r s v z","-(r + 1) * z * point + A * z * (A - v) * square_root"],
 ["saturated_boundary_value","saturatedCorrespondence A B r 0 (r * A) z - 4 * (r + 1) * (5 * A ^ 2 - 3 * B * z)","2 * (r + 2) * A ^ 2 * square_root"],
 ["conjugate_boundary_correspondence","correspondence A r 0 (-r * A) z - 2 * r * (r + 1) * A * z","-(A * z) * square_root"],
 ["conjugate_boundary_denominator","ordinateDenominator A r 0 (-r * A) z + 2 * r * A","0"],
 ["conjugate_boundary_numerator","ordinateNumerator A B r 0 (-r * A) 0 - 20 * A ^ 2","(4 - r) * A ^ 2 * square_root"],
 ["conjugate_boundary_second_ordinate","ordinateNumerator A B r 0 (-r * A) 0 - (-r * A) * (2 * ordinateDenominator A r 0 (-r * A) 0)","-(r * A ^ 2) * square_root"]
 ].map(([name,goal,certificate])=>{
   const theorem=saturationSource.match(new RegExp("theorem "+name+"\\b([\\s\\S]*?)(?=\\n(?:theorem|end|#print)|$)"));
   if(!theorem)throw Error("missing theorem "+name);
   if(certificate!=="0"&&!theorem[1].includes("linear_combination "+certificate))throw Error("certificate mismatch "+name);
   return {name,goal,certificate,residual_terms:sub(evaluate(goal,saturationEnvironment),evaluate(certificate,saturationEnvironment)).size};
 });
 return {saturationChecks,
boundaryChecks,arithmetic:"Exact sparse multivariate integer polynomials",variables:names,parsed_definitions:definitions,parsed_certificates:combinations,identities:[{name:"denominator_norm",left_terms:normLeft.size,right_terms:normRight.size,residual_terms:sub(normLeft,normRight).size},{name:"weighted_denominator_difference",left_terms:weightedLeft.size,right_terms:weightedRight.size,residual_terms:sub(weightedLeft,weightedRight).size}]};
};
const result = replay(...sources);
if (result.identities.concat(result.boundaryChecks, result.saturationChecks)
    .some(row => row.residual_terms !== 0)) {
  throw new Error("A polynomial certificate has a nonzero residual");
}
result.native_status = "PENDING";
result.source_sha256 = expected;
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
