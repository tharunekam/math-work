import { readFileSync } from "node:fs";

function compileSemanticPolynomial(label,faceMask,firstChoice,secondChoice) {
  const multiplyPrefix=label.match(/^(.*)_times_(one_minus_)?x([0-9])$/);
  if(multiplyPrefix){
    if(!/^(coordinate_nonnegative_[0-9]|coordinate_upper_[0-9]|unique_active_predecessor_[0-3]|predecessor_tangent_[0-3]_[1-9]_[1-9]|receiver_weight_bound|part_above_one_[01]|inactive_mass_[01]|extra_outgoing_lower_[0-4]|extra_outgoing_upper_[0-4]|directional_pair_[0-4][0-4]_[01]|first_minimum_order_[0-4]|second_minimum_order_[0-4]|per_witness_charge_cancelled)$/.test(multiplyPrefix[1]))throw new Error("Multiplier requires a linear semantic row");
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
    const strong=label.match(/^strong_deletion_(square|incoming)_([0-4])$/);
    if(strong){
      const i=Number(strong[2]),half=i===4?2:1;
      if(strong[1]==="square")return(i<2?3:6)*p[i]*p[i]+2*Z-1;
      return 3*p[i]*(total[1-activeSide(i)]-1+r[i])+half*(2*Z-1);
    }
    const reciprocal=label.match(/^reciprocal_charge_([1-7])_([1-5])_([1-4])_([1-5])_([1-4])$/);
    if(reciprocal){
      if(faceMask!==4||firstChoice<0||secondChoice!==2)throw new Error("Reciprocal row outside its chart");
      const [selection,n,d,u,v]=reciprocal.slice(1).map(Number);
      const denomW=2*n*n,denomXY=2*u*u;
      const s=2-beta-delta-epsilon;
      const wLowerNumerator=denomW*(beta+delta-1)+2*n*d-d*d*q;
      const xLowerNumerator=denomXY*(gamma-B)+2*u*v-v*v*s;
      const yLowerNumerator=denomXY*(alpha-D)+2*u*v-v*v*s;
      const pairFirst=[A+D,A+E,D+E][firstChoice],pairSecond=B+E;
      const usedY=B+(firstChoice===0?A:firstChoice===2?E:0);
      let spent=0;
      if(selection&1)spent+=denomXY*wLowerNumerator*(pairFirst+pairSecond);
      if(selection&2)spent+=denomW*xLowerNumerator*pairFirst;
      if(selection&4)spent+=denomW*yLowerNumerator*usedY;
      const externalReciprocalBudget=6*(D*delta+B*beta+A*alpha+C*gamma+A*alpha+C*gamma)
        -3*r.reduce((sum,x)=>sum+x*x,0)-8*(A*B+A*D+B*D);
      return denomW*denomXY*externalReciprocalBudget-8*spent;
    }
    if(label==="unordered_mixed_charge")return 6*epsilon-8*((faceMask&16?0:A*D)+(faceMask&32?0:C*B));
    if(label==="side_cost_A")return 2*(A*alpha+C*gamma)-(B*beta+D*delta+E*epsilon);
    if(label==="side_cost_B")return 2*(B*beta+D*delta+E*epsilon)-(A*alpha+C*gamma);
    const sideTangent=label.match(/^side_tangent_([01])_([0-4]{2,3})_4$/);
    if(sideTangent){
      const part=Number(sideTangent[1]),vertices=part===0?[0,1]:[2,3,4],n=sideTangent[2].split("").map(Number);
      if(n.length!==vertices.length)throw new Error("Invalid side-tangent dimension");
      const za=A*alpha+C*gamma,zb=B*beta+D*delta+E*epsilon;
      return 16*(part===0?4*za-2*zb:4*zb-2*za)+vertices.reduce((sum,i,k)=>
        sum-24*n[k]*p[i]*r[i]+3*n[k]*n[k]*p[i],0);
    }
    if(label==="violation_gap_nonnegative")return 1-2*Z;
    const curved=label.match(/^predecessor_(unit|outcap|sharp_outcap|tangent)_([0-3])(?:_([1-9])_([1-9]))?$/);
    if(curved){
      const kind=curved[1],vertex=Number(curved[2]),predecessor=[3,2,0,1][vertex];
      let pairMass=0,farMass=0;
      for(let f=0;f<faces.length;f++){
        if(!(faceMask&(1<<f))||!faces[f].includes(vertex))continue;
        if(faces[f].includes(predecessor))pairMass+=p[faces[f].find(v=>v!==vertex&&v!==predecessor)];
        else farMass+=faces[f].filter(v=>v!==vertex).reduce((prob,v)=>prob*p[v],1);
      }
      const slack=6*r[predecessor]-8*pairMass;
      if(kind==="tangent"){
        const n=Number(curved[3]),d=Number(curved[4]);
        return d*d*slack+3*n*n*p[predecessor]-6*n*d*r[vertex];
      }
      const higher=[3,2,0,1][predecessor];
      const cap=kind==="unit"?1:kind==="sharp_outcap"?1-r[higher]-activeOut[higher]+p[predecessor]:1-r[higher];
      return cap*slack-3*r[vertex]*r[vertex]-8*farMass;
    }
    const unique=label.match(/^unique_active_predecessor_([0-3])$/);
    if(unique){
      const vertex=Number(unique[1]),predecessor=[3,2,0,1][vertex];
      let pairMass=0;
      for(let f=0;f<faces.length;f++)if((faceMask&(1<<f))&&faces[f].includes(vertex)&&faces[f].includes(predecessor))
        pairMass+=p[faces[f].find(v=>v!==vertex&&v!==predecessor)];
      return 6*r[predecessor]-8*pairMass;
    }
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

function verifyCompleteReceivingBoth(packet) {
 const proofs=[],keys=new Set(),certIndices=[],orders=[];
 let rows=0,minGap=null;
 const swap=mask=>((mask&1)<<1)|((mask&2)>>1)|((mask&4)<<1)|((mask&8)>>1)|((mask&16)<<1)|((mask&32)>>1);
 for(const chart of packet.certificates){
  const key=[chart.use,chart.faceMask,chart.firstChoice,chart.secondChoice].join("/");
  if(keys.has(key))throw new Error("Duplicate proof "+key);keys.add(key);
  if(!["required_subset","complete_unordered","complete_ordered"].includes(chart.use))throw new Error("Invalid proof coverage");
  if(chart.use==="complete_ordered"&&(chart.firstChoice<0||chart.firstChoice>2||chart.secondChoice<0||chart.secondChoice>2))throw new Error("Invalid order chart");
  if(chart.use!=="complete_ordered"&&(chart.firstChoice!==-1||chart.secondChoice!==-1))throw new Error("Unexpected order-related inputs");
  const combined=Array(65).fill(0n);let upper=0n;
  for(const entry of chart.weights){
   if(chart.use!=="complete_ordered"&&/minimum_order|per_witness|reciprocal_charge/.test(entry.label))throw new Error("Order-dependent premise");
   if(chart.use==="required_subset"&&/unordered_mixed_charge/.test(entry.label))throw new Error("Missing-face absence premise in subset proof");
   const w=BigInt(entry.multiplier);if(w<=0n)throw new Error("Nonpositive multiplier");
   const row=interpolateQuadratic(compileSemanticPolynomial(entry.label,chart.faceMask,chart.firstChoice,chart.secondChoice));
   upper+=w*BigInt(row.bound);row.row.forEach((value,i)=>combined[i]+=w*BigInt(value));rows++;
  }
  const lower=combined.reduce((s,v)=>s+(v<0n?v:0n),0n),gap=lower-upper;
  if(gap<=0n||chart.combined_bound!==upper.toString()||chart.box_lower!==lower.toString()||chart.gap!==gap.toString())throw new Error("Failed strict box gap at "+key);
  if(minGap===null||gap<minGap)minGap=gap;
  proofs.push({use:chart.use,face_mask:chart.faceMask,first_order:chart.firstChoice,second_order:chart.secondChoice,
   weighted_rows:chart.weights.length,combined_bound:upper.toString(),box_lower:lower.toString(),gap:gap.toString()});
 }
 const coverCounts={required_subset:0,complete_unordered:0,complete_ordered:0};
 for(let mask=1;mask<64;mask++){
  if(!(mask&15))continue;
  for(let first=0;first<3;first++)for(let second=0;second<3;second++){
   const found=packet.certificates.findIndex(chart=>{
     for(const sym of [false,true]){
      const testMask=sym?swap(chart.faceMask):chart.faceMask;
      if(chart.use==="required_subset"){if((mask&testMask)===testMask)return true;continue;}
      if(mask!==testMask)continue;
      if(chart.use==="complete_unordered")return true;
      if(first===(sym?chart.secondChoice:chart.firstChoice)&&second===(sym?chart.firstChoice:chart.secondChoice))return true;
     }
     return false;
   });
   if(found<0)throw new Error("Uncovered complete family/order chart "+[mask,first,second].join("/"));
   coverCounts[packet.certificates[found].use]++;certIndices.push(found);
  }
 }
 if(packet.certificates.length!==19||certIndices.length!==540||
   coverCounts.required_subset!==468||coverCounts.complete_unordered!==54||coverCounts.complete_ordered!==18)
   throw new Error("Unexpected whole-pattern coverage");
 return {status:"ALL_RECEIVING_BOTH_FIVE_ACTIVE_FAMILIES_EXCLUDED_UNDER_STATED_PREMISES",
  coefficient:8,explicit_integer_certificates:proofs.length,complete_face_families:60,
  order_subcells_per_family:9,verified_family_order_subcells:certIndices.length,coverage_by_proof_type:coverCounts,
  semantic_polynomial_rows:rows,independent_integer_coefficients:66*rows,minimum_strict_integer_gap:minGap.toString(),
  remaining_receiving_both_families:0,duplicate_neighbourhood_pattern:"open",larger_active_patterns:"open",
  registered_erdos712:"open",proofs};
}

const packet = JSON.parse(readFileSync(new URL("./receiving-both-complete-certs.json", import.meta.url), "utf8"));
console.log(JSON.stringify(verifyCompleteReceivingBoth(packet), null, 2));
