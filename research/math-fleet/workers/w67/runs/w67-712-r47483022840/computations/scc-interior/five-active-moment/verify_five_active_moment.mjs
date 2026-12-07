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

function verifyFiveActiveMomentPacket(packet) {
  const labelsSeen=new Set();
  let totalRows=0,coefficients=0,minimumGap=null;
  const chartResults=[];
  for(const chart of packet.charts){
    const key=[chart.faceMask,chart.firstChoice,chart.secondChoice].join("/");
    if(labelsSeen.has(key))throw new Error("Duplicate order chart "+key);
    labelsSeen.add(key);
    const combined=Array(65).fill(0n);let upper=0n;
    for(const entry of chart.weights){
      const multiplier=BigInt(entry.multiplier);
      if(multiplier<=0n)throw new Error("Nonpositive certificate multiplier");
      const evaluate=compileSemanticPolynomial(entry.label,chart.faceMask,chart.firstChoice,chart.secondChoice);
      const polynomial=interpolateQuadratic(evaluate);
      upper+=multiplier*BigInt(polynomial.bound);
      for(let i=0;i<65;i++)combined[i]+=multiplier*BigInt(polynomial.row[i]);
      totalRows++;coefficients+=66;
    }
    const lower=combined.reduce((sum,value)=>sum+(value<0n?value:0n),0n);
    const gap=lower-upper;
    if(gap<=0n||upper.toString()!==chart.combined_bound||lower.toString()!==chart.box_lower||
      gap.toString()!==chart.gap)throw new Error("Integer box discrepancy at "+key);
    if(minimumGap===null||gap<minimumGap)minimumGap=gap;
    chartResults.push({face_mask:chart.faceMask,first_order:chart.firstChoice,second_order:chart.secondChoice,
      weighted_rows:chart.weights.length,combined_bound:upper.toString(),box_lower:lower.toString(),gap:gap.toString()});
  }
  for(const mask of [15,31,63])for(let first=0;first<3;first++)for(let second=0;second<3;second++)
    if(!labelsSeen.has([mask,first,second].join("/")))throw new Error("Missing full-family chart");
  for(const [first,second]of [[0,2],[2,0],[2,2]])
    if(!labelsSeen.has([12,first,second].join("/")))throw new Error("Missing partial-family chart");
  if(labelsSeen.size!==30)throw new Error("Unexpected chart count");
  const swapMask=mask=>((mask&1)<<1)|((mask&2)>>1)|((mask&4)<<1)|((mask&8)>>1)|((mask&16)<<1)|((mask&32)>>1);
  if(swapMask(15)!==15||swapMask(31)!==47||swapMask(63)!==63||swapMask(12)!==12)
    throw new Error("Active-family symmetry mismatch");
  return {
    status:"EXACT_INTEGER_CHART_CERTIFICATES_VERIFIED",
    coefficient:8,
    complete_active_family_masks:[15,31,47,63],
    explicitly_verified_complete_families:[15,31,63],
    symmetry_transport:"The simultaneous swap a<->c and b<->d takes mask31 to mask47",
    partial_active_family_mask:12,
    partial_order_subcells:[[0,2],[2,0],[2,2]],
    explicit_charts:chartResults.length,
    semantic_polynomial_rows:totalRows,
    reconstructed_integer_coefficients:coefficients,
    minimum_strict_integer_gap:minimumGap.toString(),
    arithmetic:"Independent polynomial interpolation and BigInt certificate combinations",
    charts:chartResults
  };
}

const packet = JSON.parse(readFileSync(new URL("./five-active-moment-certificates.json", import.meta.url), "utf8"));
console.log(JSON.stringify(verifyFiveActiveMomentPacket(packet), null, 2));
