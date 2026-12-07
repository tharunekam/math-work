function extractNumericLayer(source){
 const names=["primes23","stripDiv","stripRem","phiLoop","cap","rangeMask","addLayerAux","addLayer","fx","fz","fy","m0","m1","m2","m3","excList","orBits","excMask"];
 function body(name){const pat=new RegExp("^private def "+name+"\\b","m");const start=source.search(pat);if(start<0)throw Error("Prefix missing "+name);const tail=source.slice(start);const end=tail.search(/\n(?=(?:private (?:def|theorem)|end OMAProof|set_option |\/-|-- |theorem OMA))/);return tail.slice(0,end<0?tail.length:end).trimEnd()}
 const m=source.slice(source.indexOf("set_option maxRecDepth 8192 in"),source.indexOf("\nend OMAProofA262982")).trim();
 if(!m.includes("private theorem masks_ok :")||!m.endsWith("decide +kernel"))throw Error("Missing exact mask computation");
 return "prelude\nimport Init.Data.Nat.Bitwise.Basic\nimport Init.Data.List.Lemmas\nimport Init.Omega\nimport Init.TacticsExtra\n\n"+names.map(body).join("\n\n").replaceAll("ℕ","Nat")+"\n\n"+m+"\n\n#print axioms masks_ok\n"
}
module.exports=extractNumericLayer;
