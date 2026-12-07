import { readFileSync } from "node:fs";

function compileSemanticPolynomial(label,faceMask,firstChoice,secondChoice) {
  const multiplyPrefix=label.match(/^(.*)_times_(one_minus_)?x([0-9])$/);
  if(multiplyPrefix){
    if(!/^(coordinate_nonnegative_[0-9]|coordinate_upper_[0-9]|receiver_weight_bound|part_above_one_[01]|inactive_mass_[01]|extra_outgoing_lower_[0-4]|extra_outgoing_upper_[0-4]|directional_pair_[0-4][0-4]_[01]|first_minimum_order_[0-4]|second_minimum_order_[0-4]|per_witness_charge_cancelled)$/.test(multiplyPrefix[1]))throw new Error("Multiplier requires a linear semantic row");
    const base=compileSemanticPolynomial(multiplyPrefix[1],faceMask,firstChoice,secondChoice);
    const variable=Number(multiplyPrefix[3]),complement=!!multiplyPrefix[2];
    return point=>base(point)*(complement?1-point[variable]:point[variable]);
  }
  const match=label.match(/^(coordinate_nonnegative|coordinate_upper|part_above_one|inactive_mass|side_hessian_diagonal|extra_outgoing_lower|extra_outgoing_upper|stationary_marginal|coarse_single_deletion|first_minimum_order|second_minimum_order)_([0-9])$/);
  const pair=label.match(/^directional_pair_([0-4])([0-4])_([01])$/);
  const tangent=label.match(/^square_tangent_([0-9])_([1-4])$/);
  const diffSquare=label.match(/^difference_square_([0-9])([0-9])$/);
  const order=match?Number(match[2]):null;
  const faces=[[0,1,2],[0,1,3],[0,2,3],[1,2,3],[0,3,4],[1,2,4]];
  const neighbours=[[2,4],[3,4],[1],[0],[]];
  const direction=(i,j)=>neighbours[i].includes(j);
  const activeSide=i=>i<2?0:1;
  return point=>{
    const p=point.slice(0,5),r=point.slice(5);
    const [A,C,B,D,E]=p,[alpha,gamma,beta,delta,epsilon]=r;
    const q=1-alpha-gamma-E;
    const total=[3-beta-delta-epsilon,1+q];
    const h=[A+C,B+D+E];
    const inactive=[total[0]-h[0],total[1]-h[1]];
    const Z=A*alpha+C*gamma+B*beta+D*delta+E*epsilon;
    const activeOut=[B+E,D+E,C,A,0];
    const activeIncomingResidual=[D*delta,B*beta,A*alpha,C*gamma,A*alpha+C*gamma];
    if(label==="first_moment")return Z-1+q*(total[0]-1);
    if(label==="receiver_weight_bound")return q-E;
    if(label==="coarse_inactive_deletion")return 6*h[0]*h[0]+9*h[1]*h[1]+2*Z-1;
    if(label==="per_witness_charge"||label==="per_witness_charge_cancelled"){
      if(label==="per_witness_charge_cancelled"&&((!(faceMask&16)&&firstChoice===0)||(!(faceMask&32)&&secondChoice===0)))throw new Error("Invalid cancellation of receiver weight");
      const selected=[];
      if(!(faceMask&16))selected.push([[A,D],[A,E],[D,E]][firstChoice]);
      if(!(faceMask&32))selected.push([[C,B],[C,E],[B,E]][secondChoice]);
      if(label==="per_witness_charge")return 6*E*epsilon-8*selected.reduce((s,[x,y])=>s+x*y,0);
      const factors=[];
      if(!(faceMask&16))factors.push(firstChoice===1?A:D);
      if(!(faceMask&32))factors.push(secondChoice===1?C:B);
      return 6*epsilon-8*factors.reduce((s,x)=>s+x,0);
    }
    if(match){
      const i=order;
      switch(match[1]){
        case "coordinate_nonnegative":return point[i];
        case "coordinate_upper":return 1-point[i];
        case "part_above_one":return total[i]-1;
        case "inactive_mass":return inactive[i];
        case "side_hessian_diagonal":return 3*h[i]-2*Z;
        case "extra_outgoing_lower":return 1-r[i]-activeOut[i];
        case "extra_outgoing_upper":return inactive[1-activeSide(i)]-1+r[i]+activeOut[i];
        case "stationary_marginal":{
          let lower=0;
          for(let f=0;f<faces.length;f++)if((faceMask&(1<<f))&&faces[f].includes(i))
            lower+=faces[f].filter(j=>j!==i).reduce((product,j)=>product*p[j],1);
          return 6*activeIncomingResidual[i]-3*r[i]*r[i]-8*lower;
        }
        case "coarse_single_deletion":return(i<2?6:9)*p[i]*p[i]+2*Z-1;
        case "first_minimum_order":return p[[4,3,0][firstChoice]]-p[i];
        case "second_minimum_order":return p[[4,2,1][secondChoice]]-p[i];
      }
    }
    if(pair){
      const destination=Number(pair[1]),source=Number(pair[2]),which=Number(pair[3]);
      let commonOut=0,commonIn=0,missing=0;
      for(let v=0;v<5;v++){
        if(direction(destination,v)&&direction(source,v))commonOut+=p[v];
        if(direction(v,destination)&&direction(v,source))commonIn+=p[v];
      }
      for(let f=0;f<faces.length;f++)if((faceMask&(1<<f))&&faces[f].includes(destination)&&faces[f].includes(source))
        missing+=p[faces[f].find(v=>v!==destination&&v!==source)];
      const chosen=which===0?commonOut:2-r[destination]-r[source]-total[1-activeSide(destination)]+commonIn;
      return 3*(1-r[destination]-chosen+activeOut[source]-commonOut)-8*missing;
    }
    if(tangent)return(4*point[Number(tangent[1])]-Number(tangent[2]))**2;
    if(diffSquare)return(point[Number(diffSquare[1])]-point[Number(diffSquare[2])])**2;
    throw new Error("Unknown semantic row "+label);
  };
}

function interpolateQuadratic(evaluate) {
  const origin=Array(10).fill(0),constant=evaluate(origin);
  const unitValues=[],twiceValues=[],linear=[],squares=[];
  for(let i=0;i<10;i++){
    const unit=origin.slice();unit[i]=1;const atOne=evaluate(unit);
    const twice=origin.slice();twice[i]=2;const atTwo=evaluate(twice);
    const square=(atTwo-2*atOne+constant)/2;
    unitValues.push(atOne);twiceValues.push(atTwo);squares.push(square);
    linear.push(atOne-constant-square);
  }
  const coefficients=[...linear];
  for(let i=0;i<10;i++)for(let j=i;j<10;j++){
    if(i===j){coefficients.push(squares[i]);continue;}
    const point=origin.slice();point[i]=1;point[j]=1;
    coefficients.push(evaluate(point)-unitValues[i]-unitValues[j]+constant);
  }
  if(!Number.isSafeInteger(constant)||coefficients.some(value=>!Number.isSafeInteger(value)))throw new Error("Noninteger row reconstruction");
  return {bound:constant,row:coefficients.map(value=>-value)};
}

function verifyFiveActiveMomentExtension(packet) {
  const keys=new Set(),coverage=new Set(),results=[];
  let weightedRows=0,minimumGap=null;
  const swap=mask=>((mask&1)<<1)|((mask&2)>>1)|((mask&4)<<1)|((mask&8)>>1)|((mask&16)<<1)|((mask&32)>>1);
  for(const chart of packet.charts){
    const key=[chart.faceMask,chart.firstChoice,chart.secondChoice].join("/");
    if(keys.has(key))throw new Error("Duplicate certificate "+key);
    keys.add(key);
    let upper=0n;const combined=Array(65).fill(0n);
    for(const entry of chart.weights){
      const weight=BigInt(entry.multiplier);
      if(weight<=0n)throw new Error("Nonpositive multiplier");
      const polynomial=interpolateQuadratic(compileSemanticPolynomial(entry.label,chart.faceMask,chart.firstChoice,chart.secondChoice));
      upper+=weight*BigInt(polynomial.bound);
      for(let i=0;i<65;i++)combined[i]+=weight*BigInt(polynomial.row[i]);
      weightedRows++;
    }
    const lower=combined.reduce((s,value)=>s+(value<0n?value:0n),0n),gap=lower-upper;
    if(gap<=0n||upper.toString()!==chart.combined_bound||lower.toString()!==chart.box_lower||gap.toString()!==chart.gap)
      throw new Error("Certificate disagreement at "+key);
    if(minimumGap===null||gap<minimumGap)minimumGap=gap;
    coverage.add(key);coverage.add([swap(chart.faceMask),chart.secondChoice,chart.firstChoice].join("/"));
    results.push({face_mask:chart.faceMask,first_order:chart.firstChoice,second_order:chart.secondChoice,
      weighted_rows:chart.weights.length,combined_bound:upper.toString(),box_lower:lower.toString(),gap:gap.toString()});
  }
  const counts={};
  for(const key of coverage){const mask=key.split("/")[0];counts[mask]=(counts[mask]??0)+1;}
  const full=Object.keys(counts).filter(mask=>counts[mask]===9).map(Number).sort((a,b)=>a-b);
  if(JSON.stringify(full)!==JSON.stringify([27,39,51])||keys.size!==57||coverage.size!==109)
    throw new Error("Expected extension chart coverage disagrees");
  return {
    status:"EXACT_INTEGER_CHART_EXTENSION_VERIFIED",
    coefficient:8,
    explicit_certificates:keys.size,
    covered_order_subcells_with_symmetry:coverage.size,
    newly_completed_active_family_masks:full,
    completed_family_masks_with_first_packet:[15,27,31,39,47,51,63],
    covered_subcells_by_family:counts,
    semantic_polynomial_rows:weightedRows,
    reconstructed_integer_coefficients:66*weightedRows,
    minimum_strict_integer_gap:minimumGap.toString(),
    charts:results
  };
}

const packet = JSON.parse(readFileSync(new URL("./five-active-moment-extension.json", import.meta.url), "utf8"));
console.log(JSON.stringify(verifyFiveActiveMomentExtension(packet), null, 2));
