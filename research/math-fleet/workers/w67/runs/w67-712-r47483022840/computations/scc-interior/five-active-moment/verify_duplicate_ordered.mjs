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

function coverCostBySubsets(mask,priceMask,thresholdMask) {
 const cacheKey=mask+","+priceMask+","+thresholdMask;
 if(coverCostBySubsets.cache.has(cacheKey))return coverCostBySubsets.cache.get(cacheKey);
 const ordinaryFaces=["012","013","023","123","034","014","134"].map(word=>[...word].map(Number));
 const arcs=new Set(["02","04","21","13","30","41"]);
 const pairs=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)pairs.push([i,j]);
 const result=[];
 for(const enteredBy of [[2,3,4],[0,1]]){
  const size=1<<enteredBy.length,costs=Array(size).fill(0);
  for(let state=1;state<size;state++){
   const cycles=[];
   const direction=(i,j)=>{
    if(i<5&&j<5)return arcs.has(String(i)+j);
    const k=enteredBy.indexOf(i===5?j:i);
    return k>=0&&(i===5?!(state&(1<<k)):!!(state&(1<<k)));
   };
   for(let f=0;f<ordinaryFaces.length;f++)if(!(mask&(1<<f))){
    const tri=ordinaryFaces[f];
    let cycle=false;
    for(const i of tri)for(const j of tri)for(const k of tri)
     if(i!==j&&i!==k&&j!==k&&direction(5,i)&&direction(i,j)&&direction(j,k)&&direction(k,5))cycle=true;
    if(cycle)cycles.push(pairs.reduce((s,[i,j],t)=>s+(tri.includes(i)&&tri.includes(j)?1<<t:0),0));
   }
   if(!cycles.length)continue;
   const maskUnion=cycles.reduce((a,b)=>a|b,0);
   let best=Infinity;
   for(let selected=maskUnion;selected;selected=(selected-1)&maskUnion){
    if(!cycles.every(c=>!!(selected&c)))continue;
    let cost=0;
    pairs.forEach(([i,j],t)=>{if(selected&(1<<t)){
      if((priceMask&(1<<i))&&(thresholdMask&(1<<j)))cost++;
      if((priceMask&(1<<j))&&(thresholdMask&(1<<i)))cost++;
    }});
    best=Math.min(best,cost);
   }
   if(!Number.isSafeInteger(best))throw new Error("No admissible face cover");
   costs[state]=best;
  }
  const singles=enteredBy.map((_,i)=>costs[1<<i]);
  let twiceLoss=0;
  for(let state=1;state<size;state++){
   const bits=enteredBy.map((_,j)=>j).filter(j=>state&(1<<j));
   if(bits.length>1)twiceLoss=Math.max(twiceLoss,2*(bits.reduce((s,j)=>s+singles[j],0)-costs[state])/(bits.length-1));
  }
  result.push({singles,twiceLoss});
 }
 coverCostBySubsets.cache.set(cacheKey,result);
 return result;
}
coverCostBySubsets.cache=new Map();
function compileCompactRow(name,mask,order,splits=[]) {
 const times=name.match(/^(.*)_times_(one_minus_)?x([0-9])$/);
 if(times){
  const label=times[1],isLinear=/^(?:coordinate_nonnegative_[0-9]|coordinate_upper_[0-9]|unique_active_predecessor_[0234]|part_above_one_[01]|inactive_mass_[01]|extra_outgoing_(?:lower|upper)_[0-4]|directional_pair_[0-4][0-4]_[01]|predecessor_tangent_[0234]_[1-9]_[1-9]|price_order_[0-4]_[0-4]|split_[0-9]_[0-9]+_[1-9][0-9]*_(?:upper|lower))$/.test(label);
  if(!isLinear)throw new Error("Nonlinear multiplier "+label);
  const base=compileCompactRow(label,mask,order,splits),index=+times[3];
  return x=>base(x)*(times[2]?1-x[index]:x[index]);
 }
 const priceOrder=name.match(/^price_order_([0-4])_([0-4])$/);
 if(priceOrder){
  const i=+priceOrder[1],j=+priceOrder[2],rank=order.indexOf(i);
  if(i===j||rank<0||order.slice(0,rank).includes(j))throw new Error("Order inequality outside chart");
  return x=>x[j]-x[i];
 }
 const branch=name.match(/^split_([0-9])_([0-9]+)_([1-9][0-9]*)_(lower|upper)$/);
 if(branch){
  const [i,n,d]=branch.slice(1,4).map(Number),lower=branch[4]==="lower";
  if(!splits.some(s=>s.index===i&&s.numerator===n&&s.denominator===d&&s.lower===lower))throw new Error("Unlicensed split");
  return x=>(lower?1:-1)*(d*x[i]-n);
 }
 const price=name.match(/^overlap_price_([0-4]+)_([1-9][0-9]*)_([1-9][0-9]*)_([1-9][0-9]*)_([1-9][0-9]*)_([1-9][0-9]*)$/);
 if(price){
  if(price[1]!==order.join(""))throw new Error("Price partition mismatch");
  const [priceMask,n,d,a,b]=price.slice(2).map(Number);
  if(priceMask>31)throw new Error("Bad price subset");
  const coeffs=order.map((_,rank)=>{
    const ready=31-order.slice(0,rank).reduce((s,i)=>s+(1<<i),0);
    return coverCostBySubsets(mask,priceMask,ready);
  });
  return x=>{
   const [A,C,B,D,E,alpha,gamma,beta,delta,eps]=x,p=x.slice(0,5);
   const q=1-alpha-gamma,s=2-beta-delta-eps-C;
   const targets=[[1-beta-C,1-delta-A,1-eps-C],[1-alpha-B-E,1-gamma-D]];
   const Q=2*n*n,S=2*a*a,scale=2*Q*S;
   let budget=0;
   for(let i=0;i<5;i++)if(priceMask&(1<<i))budget+=compileDuplicateRow("stationary_marginal_"+i,mask)(x);
   let charges=0;
   for(let rank=0;rank<order.length;rank++){
    const increment=p[order[rank]]-(rank?p[order[rank-1]]:0);
    const [one,two]=coeffs[rank];
    const base=one.singles.reduce((sum,c,i)=>sum+c*targets[0][i],0)+two.singles.reduce((sum,c,i)=>sum+c*targets[1][i],0);
    charges+=increment*(scale*base-one.twiceLoss*S*(Q*s-2*n*d+d*d*q)-two.twiceLoss*Q*(S*q-2*a*b+b*b*s));
   }
   return scale*budget-8*charges;
  };
 }
 const more=name.match(/^(predecessor_outcap|predecessor_sharp_outcap|strong_deletion_incoming)_([0-4])$/);
 if(more)return x=>{
  const p=x.slice(0,5),r=x.slice(5),[A,C,B,D,E]=p,out=[B+E,D,C,A,C],i=+more[2];
  const Z=p.reduce((s,v,j)=>s+v*r[j],0),other=i<2?2-r[0]-r[1]:3-r[2]-r[3]-r[4]-C;
  if(more[1]==="strong_deletion_incoming")return 3*p[i]*(other-1+r[i])+2*Z-1;
  const pred=[3,null,0,1,0][i],h=[3,2,0,1,0][pred];
  if(pred===null)throw new Error("Invalid unique predecessor");
  const slack=compileDuplicateRow("unique_active_predecessor_"+i,mask)(x);
  const rem=slack-compileDuplicateRow("predecessor_unit_"+i,mask)(x);
  const cap=1-r[h]-(more[1]==="predecessor_sharp_outcap"?out[h]-p[pred]:0);
  return cap*slack-rem;
 };
 if(["twin_combined_square","twin_combined_product","twin_combined_distinguishing_upper","side_cost_A","side_cost_B"].includes(name))return x=>{
  const[A,C,B,D,E,alpha,gamma,beta,delta,eps]=x,za=A*alpha+C*gamma,zb=B*beta+D*delta+E*eps,Z=za+zb;
  if(name==="twin_combined_square")return 6*(B+E)**2+16*Z-8;
  if(name==="twin_combined_product")return 3*B*E+2*Z-1;
  if(name==="twin_combined_distinguishing_upper")return 3*(B+E)*(2-beta-eps-2*C)+16*Z-8;
  if(name==="side_cost_A")return 2*za-zb;
  return 2*zb-za;
 };
 return compileDuplicateRow(name,mask);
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

function verifyOrderedPacket(packet) {
 const swap=m=>(m&2)|((m&1)<<5)|((m&32)>>5)|((m&4)<<2)|((m&16)>>2)|((m&8)<<3)|((m&64)>>3);
 const preexisting=[3,6,10,17,24,105],twin=i=>i===2?4:i===4?2:i;
 const orders=[];
 function visit(order){if(order.length===5)orders.push(order);else for(let i=0;i<5;i++)if(!order.includes(i))visit(order.concat(i));}
 visit([]);
 let rows=0,minGap=null;
 const checked=packet.certificates.map(cert=>{
  if(cert.order.length<1||cert.order.length>5||new Set(cert.order).size!==cert.order.length||
    !cert.order.every(i=>Number.isInteger(i)&&i>=0&&i<5))throw new Error("Bad order");
  if(!Number.isInteger(cert.mask)||cert.mask<0||cert.mask>=128||!(cert.mask&15)||!(cert.mask&114))throw new Error("Invalid complete face family");
  const combined=Array(65).fill(0n);let rhs=0n;
  for(const item of cert.weights){
   const w=BigInt(item.multiplier);if(w<=0n)throw new Error("Nonpositive multiplier");
   const poly=interpolateQuadratic(compileCompactRow(item.label,cert.mask,cert.order,cert.splits??[]));
   rhs+=w*BigInt(poly.bound);
   poly.row.forEach((c,i)=>combined[i]+=w*BigInt(c));rows++;
  }
  const lower=combined.reduce((sum,val)=>sum+(val<0n?val:0n),0n),gap=lower-rhs;
  if(gap<=0n||String(gap)!==cert.gap||String(rhs)!==cert.combined_bound||String(lower)!==cert.box_lower)throw new Error("Failed exact integer box");
  if(minGap===null||gap<minGap)minGap=gap;
  return {mask:cert.mask,order:cert.order,rows:cert.weights.length,gap:String(gap)};
 });
 const excluded=[],remaining=[],orderCoverage={};
 for(let m=0;m<128;m++)if((m&15)&&(m&114)){
  if(preexisting.some(h=>(m&h)===h||(m&swap(h))===swap(h))){excluded.push(m);continue;}
  let total=0;
  for(const order of orders){
   const matched=packet.certificates.some(c=>!c.splits?.length&&
    ((c.mask===m&&c.order.every((v,j)=>order[j]===v))||
     (swap(c.mask)===m&&c.order.every((v,j)=>order[j]===twin(v)))));
   if(matched)total++;
  }
  orderCoverage[m]=total;
  if(total===120)excluded.push(m);else remaining.push(m);
 }
 if(excluded.length+remaining.length!==113)throw new Error("Complete-mask enumeration failed");
 return {status:"EXACT_DUPLICATE_ORDER_BOXES_VERIFIED",coefficient:8,complete_face_families:113,
  previous_required_face_subsets:preexisting,previous_exact_proof_tree:"5b6e5f63bc872d13102d80e528a707fba5241510",
  unordered_family_count_eliminated:excluded.length,fully_excluded_families:excluded,remaining_families:remaining,
  ordered_cells_eliminated_among_previous_ten:orderCoverage,certificate_count:checked.length,selected_semantic_rows:rows,
  independently_reconstructed_coefficients:66*rows,minimum_strict_integer_gap:String(minGap),proofs:checked};
}

const packet=JSON.parse(readFileSync(new URL("./duplicate-ordered-certs.json",import.meta.url),"utf8"));
const result=verifyOrderedPacket(packet);
if(result.unordered_family_count_eliminated!==113||result.remaining_families.length)throw new Error("Incomplete order cover");
console.log(JSON.stringify(result,null,2));
