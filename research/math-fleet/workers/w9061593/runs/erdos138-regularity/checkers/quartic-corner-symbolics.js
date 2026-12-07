function checkQuarticCornerSource(source) {
  const start=source.indexOf("def quarticCornerNumerator"), end=source.indexOf("/-- The m=3",start);
  const clauses=[...source.slice(start,end).matchAll(/^  \| (\d+) => (.+)$/gm)];
  const shifts=[...source.slice(source.indexOf("def quarticCornerShift"),start).matchAll(/^  \| (\d+) => (.+)$/gm)];
  const vars=["x","u","v","w","y"], factor=vars.map((_,i)=>8**i);
  const contributions=new Map(), seen=new Set(), parsed=new Set();
  let terms=0, intermediate=0;
  const add=(map,k,v)=>map.set(k,(map.get(k)||0)+v);
  for(let j=0;j<16;j++){
    const [_,index,expr]=clauses[j];
    if(+index!==j || +shifts[j][1]!==j)throw Error("vertex index");
    const s=shifts[j][2],positions=[0].concat(s==="0"?[]:s.split("+").map(t=>vars.indexOf(t)));
    if(positions.some(i=>i<0))throw Error("unknown coordinate");
    const parts=expr.replace(/ /g,"").match(/[+-]?[^+-]+/g),allMatch=[];
    for(const term of parts){
      const m=term.match(/^([+-]?)(?:(\d+)\*)?c(\d+)\*x(?:\^(\d+))?$/);if(!m)throw Error(term);
      const k=(m[1]==="-"?-1:1)*+(m[2]||1), coeff=+m[3], exponent=+(m[4]||1);
      if(exponent>4 || coeff>=8)throw Error("degree or coefficient");
      allMatch.push(term);parsed.add(coeff);
      let poly=new Map([[0,1]]);
      for(let step=0;step<exponent;step++){
        const next=new Map();
        for(const [mon,v] of poly)for(const i of positions)add(next,mon+factor[i],v);
        poly=next;
      }
      for(const [mon,v] of poly){const key=coeff+":"+mon;add(contributions,key,k*v);seen.add(key);intermediate++;}
      terms++;
    }
    if(allMatch.join("")!==expr.replace(/ /g,""))throw Error("unparsed expression");
  }
  if(clauses.length!==16 || shifts.length!==16 || parsed.size!==8)throw Error("dimension");
  const expected=new Map();
  for(let c=0;c<8;c++){let mon=factor[4];for(let i=0;i<3;i++)if(c&(1<<i))mon+=factor[i+1];expected.set(c+":"+mon,24);}
  for(const [key,v] of expected)if(contributions.get(key)!==v)throw Error("missing left monomial "+key);
  for(const [key,v] of contributions)if(v!==(expected.get(key)||0))throw Error("unwanted surviving monomial "+key);
  return {variables:vars,formal_scalar_coefficients:8,vertices:16,explicit_vertex_terms:terms,
    expanded_term_contributions:intermediate,distinct_tagged_monomials:seen.size,
    surviving_monomials:expected.size,canceled_monomials:seen.size-expected.size,integer_identity:true};
}

const {readFileSync}=require("node:fs");
const {join}=require("node:path");
console.log(JSON.stringify(checkQuarticCornerSource(readFileSync(join(__dirname,"../lean/QuarticFrequencyCorners.lean"),"utf8")),null,2));
