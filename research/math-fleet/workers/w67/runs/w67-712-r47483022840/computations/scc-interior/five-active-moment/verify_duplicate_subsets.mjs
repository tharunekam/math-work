import { readFileSync } from "node:fs";

function compileDuplicateRow(label,mask) {
 const multiplier=label.match(/^(.*)_times_(one_minus_)?x([0-9])$/);
 if(multiplier){
  if(!/^(coordinate_nonnegative_[0-9]|coordinate_upper_[0-9]|unique_active_predecessor_[0234]|part_above_one_[01]|inactive_mass_[01]|extra_outgoing_lower_[0-4]|extra_outgoing_upper_[0-4]|directional_pair_[0-4][0-4]_[01]|predecessor_tangent_[0234]_[1-9]_[1-9])$/.test(multiplier[1]))throw new Error("Invalid multiplier base "+multiplier[1]);
  const base=compileDuplicateRow(multiplier[1],mask),coordinate=Number(multiplier[3]);
  return x=>base(x)*(multiplier[2]?1-x[coordinate]:x[coordinate]);
 }
 const faces=[[0,1,2],[0,1,3],[0,2,3],[1,2,3],[0,3,4],[0,1,4],[1,3,4]];
 const outEdges=[[2,4],[3],[1],[0],[1]],arc=(i,j)=>outEdges[i].includes(j);
 const side=i=>+(i>=2),predecessor=[3,null,0,1,0];
 return x=>{
  const [A,C,B,D,E,alpha,gamma,beta,delta,epsilon]=x,p=x.slice(0,5),r=x.slice(5);
  const total=[3-beta-delta-epsilon-C,2-alpha-gamma],h=[A+C,B+D+E];
  const out=[B+E,D,C,A,C],residualIn=[D*delta,B*beta+E*epsilon,A*alpha,C*gamma,A*alpha];
  const za=A*alpha+C*gamma,zb=B*beta+D*delta+E*epsilon,Z=za+zb;
  const known=faces.filter((_,index)=>mask&(1<<index));
  if(label==="first_moment")return Z-1+(total[0]-1)*(total[1]-1);
  if(label==="violation_gap_nonnegative")return 1-2*Z;
  if(label==="twin_deletion_product")return 6*B*E+2*Z-1;
  const single=label.match(/^(coordinate_nonnegative|coordinate_upper|part_above_one|inactive_mass|extra_outgoing_lower|extra_outgoing_upper|stationary_marginal|strong_deletion_square|twin_merge_square|twin_merge_incoming)_([0-9])$/);
  if(single){
   const i=Number(single[2]);switch(single[1]){
    case "coordinate_nonnegative":return x[i];
    case "coordinate_upper":return 1-x[i];
    case "part_above_one":return total[i]-1;
    case "inactive_mass":return total[i]-h[i];
    case "extra_outgoing_lower":return 1-r[i]-out[i];
    case "extra_outgoing_upper":return total[1-side(i)]-h[1-side(i)]-1+r[i]+out[i];
    case "stationary_marginal":return 6*residualIn[i]-3*r[i]*r[i]-
      8*known.filter(f=>f.includes(i)).reduce((s,f)=>s+f.filter(v=>v!==i).reduce((v,j)=>v*p[j],1),0);
    case "strong_deletion_square":return(i<2?3:6)*p[i]*p[i]+2*Z-1;
    case "twin_merge_square":return 3*p[i]*p[i]+2*Z-1;
    case "twin_merge_incoming":return 3*p[i]*(1-r[i===2?4:2]-C)+2*Z-1;
   }
  }
  const pred=label.match(/^(unique_active_predecessor|predecessor_unit|predecessor_tangent)_([0234])(?:_([1-9])_([1-9]))?$/);
  if(pred){
   const i=Number(pred[2]),j=predecessor[i];
   const withBoth=known.filter(f=>f.includes(i)&&f.includes(j));
   const between=withBoth.reduce((s,f)=>s+p[f.find(v=>v!==i&&v!==j)],0);
   const slack=6*r[j]-8*between;
   if(pred[1]==="unique_active_predecessor")return slack;
   if(pred[1]==="predecessor_tangent"){
    const n=Number(pred[3]),d=Number(pred[4]);return d*d*slack+3*n*n*p[j]-6*n*d*r[i];
   }
   const far=known.filter(f=>f.includes(i)&&!f.includes(j)).reduce((s,f)=>
    s+f.filter(v=>v!==i).reduce((prod,v)=>prod*p[v],1),0);
   return slack-3*r[i]*r[i]-8*far;
  }
  const pair=label.match(/^directional_pair_([0-4])([0-4])_([01])$/);
  if(pair){
   const i=Number(pair[1]),j=Number(pair[2]);
   const commonOut=p.reduce((s,w,k)=>s+(arc(i,k)&&arc(j,k)?w:0),0);
   const commonIn=p.reduce((s,w,k)=>s+(arc(k,i)&&arc(k,j)?w:0),0);
   const lower=pair[3]==="0"?commonOut:2-r[i]-r[j]-total[1-side(i)]+commonIn;
   const pairMarg=known.filter(f=>f.includes(i)&&f.includes(j)).reduce((s,f)=>s+p[f.find(v=>v!==i&&v!==j)],0);
   return 3*(1-r[i]-lower+out[j]-commonOut)-8*pairMarg;
  }
  const tangent=label.match(/^side_tangent_([01])_([0-4]{2,3})_4$/);
  if(tangent){
   const part=Number(tangent[1]),vertices=part===0?[0,1]:[2,3,4],n=tangent[2].split("").map(Number);
   if(vertices.length!==n.length)throw new Error("Mismatched side costs");
   return 16*(part===0?4*za-2*zb:4*zb-2*za)+vertices.reduce((s,j,k)=>s-24*n[k]*p[j]*r[j]+3*n[k]*n[k]*p[j],0);
  }
  const sq=label.match(/^square_tangent_([0-9])_([1-4])$/);
  if(sq)return(4*x[Number(sq[1])]-Number(sq[2]))**2;
  const diff=label.match(/^difference_square_([0-9])([0-9])$/);
  if(diff)return(x[Number(diff[1])]-x[Number(diff[2])])**2;
  throw new Error("Unknown duplicate-pattern row "+label);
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

function verifyDuplicateSubsets(packet) {
 const proofs=[],masks=[];let rowCount=0,minGap=null;
 const swap=m=>(m&2)|((m&1)<<5)|((m&32)>>5)|((m&4)<<2)|((m&16)>>2)|((m&8)<<3)|((m&64)>>3);
 for(const cert of packet.certificates){
  if(masks.includes(cert.faceMask))throw new Error("Duplicate subset");
  masks.push(cert.faceMask);
  const combined=Array(65).fill(0n);let upper=0n;
  for(const item of cert.weights){
   const weight=BigInt(item.multiplier);if(weight<=0n)throw new Error("Nonpositive multiplier");
   const polynomial=interpolateQuadratic(compileDuplicateRow(item.label,cert.faceMask));
   upper+=weight*BigInt(polynomial.bound);polynomial.row.forEach((v,i)=>combined[i]+=weight*BigInt(v));
   rowCount++;
  }
  const lower=combined.reduce((s,v)=>s+(v<0n?v:0n),0n),gap=lower-upper;
  if(gap<=0n||cert.combined_bound!==upper.toString()||cert.box_lower!==lower.toString()||cert.gap!==gap.toString())throw new Error("Failed signed box certificate");
  if(minGap===null||gap<minGap)minGap=gap;
  proofs.push({required_mask:cert.faceMask,selected_rows:cert.weights.length,combined_bound:upper.toString(),box_lower:lower.toString(),gap:gap.toString()});
 }
 const covered=[],surviving=[];
 for(let m=0;m<128;m++){
  if(!(m&15)||!(m&114))continue;
  if(masks.some(h=>(m&h)===h||(m&swap(h))===swap(h)))covered.push(m);else surviving.push(m);
 }
 if(covered.length+surviving.length!==113||covered.length!==103||JSON.stringify(surviving)!==JSON.stringify([2,20,33,40,41,65,72,73,97,104]))throw new Error("Unexpected coverage");
 return {status:"DUPLICATE_PATTERN_SUBSET_CERTIFICATES_VERIFIED",coefficient:8,required_face_subsets:masks,
  complete_mask_count:113,excluded_complete_masks:covered,remaining_complete_masks:surviving,
  excluded_count:covered.length,remaining_count:surviving.length,selected_semantic_rows:rowCount,
  independently_reconstructed_coefficients:rowCount*66,minimum_integer_gap:minGap.toString(),proofs};
}

const packet = JSON.parse(readFileSync(new URL("./duplicate-subset-certs.json", import.meta.url), "utf8"));
console.log(JSON.stringify(verifyDuplicateSubsets(packet), null, 2));
