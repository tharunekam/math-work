const intervalCaps = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14];

function buildCapacityCNF(width, leftMinimum, rightMinimum) {
  if (![width,leftMinimum,rightMinimum].every(Number.isSafeInteger) ||
      width < 1 || leftMinimum < 0 || rightMinimum < 0 ||
      leftMinimum > width || rightMinimum > width) {
    throw new Error("Invalid half width or population threshold");
  }
  const tags = [];
  const rows = [];
  const thresholds = [new Map(),new Map()];
  for (const right of [false,true]) {
    for (let site = 0; site < width; site++) tags.push([right,"point",site]);
  }
  function point(right,site) {
    return (right ? width : 0) + site + 1;
  }
  function cutoff(right,length,population) {
    if (population === 0) return true;
    if (population > length) return false;
    const variable = thresholds[Number(right)].get(length+","+population);
    if (variable === undefined) throw new Error("Missing threshold variable");
    return variable;
  }
  function negate(literal) {
    return typeof literal === "boolean" ? !literal : -literal;
  }
  function normalized(literals) {
    if (literals.includes(true)) return null;
    return literals.filter(literal => literal !== false);
  }
  function append(origin,literals) {
    const clause = normalized(literals);
    if (clause !== null) rows.push({origin,clause});
  }
  for (const right of [false,true]) {
    for (let step = 1; 3*step < width; step++) {
      for (let start = 0; start+3*step < width; start++) {
        append(["base","half",right,"progression",start,step],
          [0,1,2,3].map(index => -point(right,start+index*step)));
      }
    }
    const minimum = right ? rightMinimum : leftMinimum;
    for (let length = 1; length <= width; length++) {
      for (let population = 1; population <= Math.min(length,minimum); population++) {
        tags.push([right,"threshold",length,population]);
        const variable = tags.length;
        thresholds[Number(right)].set(length+","+population,variable);
        const previous = cutoff(right,length-1,population);
        const lower = cutoff(right,length-1,population-1);
        const site = point(right,length-1);
        const origin = ["base","half",right,"counter",length-1,population-1];
        append([...origin,"inheritPos"],[negate(previous),variable]);
        append([...origin,"extendPos"],[negate(lower),-site,variable]);
        append([...origin,"sourceNeg"],[-variable,previous,lower]);
        append([...origin,"pointNeg"],[-variable,previous,site]);
      }
    }
    append(["base","half",right,"target"],[cutoff(right,width,minimum)]);
  }
  let crossingRows = 0;
  for (let step = 1; 3*step < 2*width; step++) {
    for (let start = 0; start+3*step < 2*width; start++) {
      if (start < width && width <= start+3*step) {
        append(["base","crossing",start,step],
          [0,1,2,3].map(index => -(start+index*step+1)));
        crossingRows++;
      }
    }
  }
  const baseRows = rows.length;
  const seen = new Set(rows.map(row => row.clause.join(",")));
  let duplicateCapacityRows = 0;
  for (const right of [false,true]) {
    const minimum = right ? rightMinimum : leftMinimum;
    for (let length = 1; length < intervalCaps.length && length <= width; length++) {
      const capacity = intervalCaps[length];
      for (let start = 0; start+length <= width; start++) {
        for (let population = capacity+1;
            population <= Math.min(start+length,minimum); population++) {
          const clause = normalized([
            negate(cutoff(right,start+length,population)),
            cutoff(right,start,population-capacity)
          ]);
          if (clause === null) continue;
          const key = clause.join(",");
          if (seen.has(key)) {
            duplicateCapacityRows++;
          } else {
            seen.add(key);
            rows.push({origin:["capacity",right,start,length,population],clause});
          }
        }
      }
    }
  }
  const dimacs = "p cnf "+tags.length+" "+rows.length+"\n"+
    rows.map(row => row.clause.join(" ")+" 0\n").join("");
  return {
    width,leftMinimum,rightMinimum,tags,rows,dimacs,
    statistics:{
      variables:tags.length,base_clauses:baseRows,crossing_clauses:crossingRows,
      capacity_clauses:rows.length-baseRows,
      duplicate_capacity_clauses:duplicateCapacityRows,
      clauses:rows.length
    }
  };
}

function verifyCapacityCNF(formula) {
  const {width,leftMinimum,rightMinimum,tags,rows} = formula;
  const byTag = new Map(tags.map((tag,index) => [JSON.stringify(tag),index+1]));
  const sign = (value,positive) =>
    typeof value === "boolean" ? value === positive : positive ? value : -value;
  const point = (right,site) => byTag.get(JSON.stringify([right,"point",site]));
  const cutoff = (right,length,population) => {
    if (population === 0) return true;
    if (length < population) return false;
    const result=byTag.get(JSON.stringify([right,"threshold",length,population]));
    if (result===undefined) throw new Error("Unannotated threshold");
    return result;
  };
  function originalClause(origin) {
    if (origin[0] === "capacity") {
      const [,right,start,length,population] = origin;
      if (!(start >= 0 && length >= 1 && length < intervalCaps.length &&
          start+length <= width && population <= (right ? rightMinimum : leftMinimum))) {
        throw new Error("Invalid capacity origin");
      }
      return [
        sign(cutoff(right,start+length,population),false),
        sign(cutoff(right,start,Math.max(0,population-intervalCaps[length])),true)
      ];
    }
    if (origin[0] !== "base") throw new Error("Unknown origin");
    if (origin[1] === "crossing") {
      const [, ,start,step] = origin;
      if (!(step > 0 && start >= 0 && start+3*step < 2*width))
        throw new Error("Invalid progression origin");
      return [0,1,2,3].map(index => -(start+index*step+1));
    }
    const [, ,right,kind,a,b,mode] = origin;
    if (kind === "progression") {
      if (!(b > 0 && a >= 0 && a+3*b < width))
        throw new Error("Invalid half progression");
      return [0,1,2,3].map(index => -point(right,a+index*b));
    }
    if (kind === "target")
      return [sign(cutoff(right,width,right ? rightMinimum : leftMinimum),true)];
    if (kind !== "counter") throw new Error("Unknown half origin");
    const current = cutoff(right,a+1,b+1);
    const previous = cutoff(right,a,b+1);
    const lower = cutoff(right,a,b);
    const site = point(right,a);
    const gates = {
      inheritPos:[[previous,false],[current,true]],
      extendPos:[[lower,false],[site,false],[current,true]],
      sourceNeg:[[current,false],[previous,true],[lower,true]],
      pointNeg:[[current,false],[previous,true],[site,true]]
    };
    if (!gates[mode]) throw new Error("Unknown counter gate");
    return gates[mode].map(([value,positive]) => sign(value,positive));
  }
  for (let index=0;index<rows.length;index++) {
    const row=rows[index];
    const original=originalClause(row.origin);
    if (original.includes(true)) throw new Error("Dropped true clause retained");
    const normalized=original.filter(value => value !== false);
    if (JSON.stringify(normalized)!==JSON.stringify(row.clause))
      throw new Error("Exact origin mismatch at clause "+index);
    if (row.clause.some(literal => !Number.isSafeInteger(literal) ||
        literal===0 || Math.abs(literal)>tags.length))
      throw new Error("Invalid DIMACS literal");
  }
  return {annotated_clauses:rows.length,exact_literal_order:true};
}

function verifySmallBoards(makeFormula = buildCapacityCNF, audit = verifyCapacityCNF) {
  let boards = 0;
  let satisfying = 0;
  const perWidth = [];
  for (let width=1;width<=8;width++) {
    const leftMinimum = Math.floor((width+1)/2);
    const rightMinimum = Math.floor(width/2);
    const formula = makeFormula(width,leftMinimum,rightMinimum);
    audit(formula);
    let accepted = 0;
    for (let mask=0;mask<2**(2*width);mask++) {
      const bits=Array.from({length:2*width},(_,index)=>Boolean((mask>>>index)&1));
      const prefix=[new Array(width+1).fill(0),new Array(width+1).fill(0)];
      for(let side=0;side<2;side++)
        for(let index=0;index<width;index++)
          prefix[side][index+1]=prefix[side][index]+Number(bits[side*width+index]);
      const values=formula.tags.map(([right,kind,index,population]) =>
        kind==="point" ? bits[Number(right)*width+index] :
          population<=prefix[Number(right)][index]);
      const actual=formula.rows.every(({clause}) => clause.some(literal =>
        literal>0 ? values[literal-1] : !values[-literal-1]));
      let free=true;
      for(let step=1;3*step<2*width;step++)
        for(let start=0;start+3*step<2*width;start++)
          if([0,1,2,3].every(index=>bits[start+index*step]))free=false;
      const expected=free && prefix[0][width]>=leftMinimum &&
        prefix[1][width]>=rightMinimum;
      if(actual!==expected)throw new Error("Small-board discrepancy at width "+width+" mask "+mask);
      if(actual)accepted++;
      boards++;
    }
    satisfying+=accepted;
    perWidth.push({width,left_minimum:leftMinimum,right_minimum:rightMinimum,
      boards:2**(2*width),satisfying:accepted});
  }
  return {boards,satisfying,per_width:perWidth};
}

export {intervalCaps,buildCapacityCNF,verifyCapacityCNF,verifySmallBoards};
