async function solveRowBoxPhaseOne(model,factorySource,options={}) {
  const variableCount=model.options.length;
  function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const remainder=a%b;a=b;b=remainder;}return a;}
  const representatives=new Map();
  for(let index=0;index<model.constraints.length;index++){
    const row=model.constraints[index],terms=row.terms.slice().sort((a,b)=>a[0]-b[0]);
    let divisor=0;for(const [,value]of terms)divisor=gcd(divisor,value);
    if(divisor===0){
      if(row.bound<0)return {status:"exact-infeasible",certificate:[[index,1]],lower:"0",rhs:String(row.bound),gap:String(-row.bound)};
      continue;
    }
    const key=terms.map(([column,value])=>column+":"+value/divisor).join(",");
    const previous=representatives.get(key);
    if(!previous||row.bound*previous.divisor<previous.bound*divisor)representatives.set(key,{index,divisor,bound:row.bound});
  }
  const active=[...representatives.values()].map(value=>value.index);
  const width=variableCount+2,height=active.length+1,artificial=width-1;
  const matrix=new Float64Array(width*height),positionOfVariable=new Int32Array(width+height),variableAtPosition=new Int32Array(width+height);
  for(let i=0;i<width+height;i++){positionOfVariable[i]=i;variableAtPosition[i]=i;}
  const scales=[];let minimumRow=0,minimumRhs=0;
  for(let i=0;i<active.length;i++){
    const row=model.constraints[active[i]];
    let scale=1;for(const [,coefficient]of row.terms)scale=Math.max(scale,Math.abs(coefficient));
    scales.push(scale);
    const rhs=row.bound/scale;matrix[(i+1)*width]=rhs;
    if(rhs<minimumRhs){minimumRhs=rhs;minimumRow=i+1;}
    for(const [column,value]of row.terms)matrix[(i+1)*width+column+1]=value/scale;
    matrix[(i+1)*width+artificial]=-1;
  }
  matrix[artificial]=-1;
  const tableau={matrix,width,height,positionOfVariable,variableAtPosition,deadline:Date.now()+(options.budget_ms??60000),pivots:0};
  const solver=new Function(factorySource)();
  if(minimumRow)solver.pivot(tableau,minimumRow,artificial);
  const started=Date.now();
  let status,value;
  for(let round=0;round<(options.max_rounds??3);round++){
    [status,value]=solver.simplex(tableau,{precision:options.precision??1e-8,maxPivots:options.maxPivots??10000,checkCycles:false});
    if(status!=="budget")break;
    if(options.on_budget)await options.on_budget({round:round+1,pivots:tableau.pivots,elapsed_seconds:(Date.now()-started)/1000});
    tableau.deadline=Date.now()+(options.budget_ms??45000);
  }
  const report={status,phase:status==="optimal"?value:null,variables:variableCount,full_constraints:model.constraints.length,
    distinct_constraints:active.length,pivots:tableau.pivots,elapsed_seconds:(Date.now()-started)/1000};
  if(status!=="optimal")return report;
  if(value<=1e-8){
    const primal=Array(variableCount).fill(0);
    for(let row=1;row<height;row++){
      const label=variableAtPosition[width+row];
      if(label>=1&&label<=variableCount)primal[label-1]=matrix[row*width];
    }
    let maximumViolation=Math.max(0,-Math.min(...primal));
    for(const row of model.constraints){
      const residual=row.terms.reduce((sum,[column,coefficient])=>sum+coefficient*primal[column],0)-row.bound;
      maximumViolation=Math.max(maximumViolation,residual);
    }
    return {...report,maximum_violation:maximumViolation,primal};
  }
  const weights=Array(active.length).fill(0);
  for(let column=1;column<width;column++){
    const label=variableAtPosition[column];
    if(label>width&&label<width+height)weights[label-width-1]=-matrix[column]/scales[label-width-1];
  }
  const maximum=Math.max(...weights);
  for(const factor of [1e6,1e8,1e10,1e12]){
    const certificate=weights.flatMap((weight,i)=>{
      const multiplier=Math.round(Math.max(0,weight)*factor/maximum);
      return multiplier>0?[[active[i],multiplier]]:[];
    });
    const coefficients=Array(variableCount).fill(0n);let rhs=0n;
    for(const [index,weight]of certificate){
      const row=model.constraints[index];rhs+=BigInt(weight)*BigInt(row.bound);
      for(const [column,coefficient]of row.terms)coefficients[column]+=BigInt(weight)*BigInt(coefficient);
    }
    const lower=coefficients.reduce((sum,coefficient)=>sum+(coefficient<0n?coefficient:0n),0n);
    if(lower>rhs)return {...report,status:"exact-infeasible",certificate,lower:String(lower),rhs:String(rhs),gap:String(lower-rhs)};
  }
  return {...report,status:"positive-phase-without-exact-certificate"};
}
module.exports=solveRowBoxPhaseOne;
