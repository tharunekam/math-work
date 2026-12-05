// Quartic-only certificate for the explicit axis-equivariant quadratic family.
// Run with Node.js. All polynomial coefficients and elimination steps are exact.
const zero=()=>new Map;
const constant=a=>a?new Map([['',BigInt(a)]]):zero();
const variable=i=>new Map([[String(i),1n]]);
const add=(...ps)=>{const out=zero();for(const p of ps)for(const [m,c] of p)out.set(m,(out.get(m)||0n)+c);for(const [m,c] of out)if(c===0n)out.delete(m);return out};
const scale=(a,p)=>new Map([...p].map(([m,c])=>[m,BigInt(a)*c]).filter(([,c])=>c));
const multiply=(p,q)=>{const out=zero();for(const [m,c] of p)for(const [n,d] of q){const ids=[...(m?m.split(','):[]),...(n?n.split(','):[])].map(Number).sort((a,b)=>a-b).join(',');out.set(ids,(out.get(ids)||0n)+c*d)}for(const [m,c] of out)if(!c)out.delete(m);return out};
const dot=(a,b)=>add(...a.map((v,i)=>multiply(v,b[i])));
const vAdd=(...as)=>as[0].map((_,i)=>add(...as.map(a=>a[i])));
const vScale=(s,a)=>a.map(v=>multiply(s,v));

function derivative(p,variableId){
 const out=zero();
 for(const [monomial,coefficient] of p){
  const ids=monomial?monomial.split(',').map(Number):[];
  const count=ids.filter(i=>i===variableId).length;
  if(count){ids.splice(ids.indexOf(variableId),1);out.set(ids.join(','),coefficient*BigInt(count));}
 }
 return out;
}

function coefficientMatrix(n,parameterCount) {
  const x=Array.from({length:n},(_,i)=>variable(i));
  const v=Array.from({length:n},(_,i)=>variable(n+i));
  const s=dot(x,x), t=dot(v,v), z=x[n-1], u=v[n-1], r=dot(x,v);
  const parameters=Array.from({length:parameterCount},(_,i)=>variable(2*n+i));
  const terms=[
    multiply(s,multiply(u,t)),multiply(s,multiply(u,multiply(u,u))),
    multiply(z,multiply(r,t)),multiply(z,multiply(r,multiply(u,u))),
    multiply(z,multiply(z,multiply(u,t))),multiply(z,multiply(z,multiply(u,multiply(u,u)))),
    multiply(r,multiply(r,u))
  ];
  const polynomial=add(...parameters.map((p,i)=>multiply(p,terms[i])));
  const tensor=new Map();
  for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
    const value=derivative(derivative(derivative(polynomial,n+i),n+j),n+k);
    if([...value.values()].some(c=>c%2n!==0n))throw Error("noninteger cubic coordinate");
    tensor.set([i,j,k].join(","),new Map([...value].map(([m,c])=>[m,c/2n])));
  }
  const C=(i,j,k)=>tensor.get([i,j,k].sort((a,b)=>a-b).join(","));
  const applyC=(a,b)=>Array.from({length:n},(_,i)=>add(...a.flatMap((aj,j)=>
    b.map((bk,k)=>multiply(C(i,j,k),multiply(aj,bk))))));
  const applyJ=(w,a,b)=>Array.from({length:n},(_,i)=>add(...w.flatMap((wl,l)=>a.flatMap((aj,j)=>
    b.map((bk,k)=>multiply(derivative(C(i,j,k),l),multiply(wl,multiply(aj,bk))))))));
  const F=applyC(v,v),G=applyJ(v,v,v);
  const Q=vAdd(vScale(constant(2),applyC(v,G)),vScale(constant(5),applyJ(F,v,v)),
    vScale(constant(-4),applyJ(v,v,F)));
  const pairs=[];
  for(let i=0;i<parameterCount;i++)for(let j=i;j<parameterCount;j++)pairs.push([i,j]);
  const rows=new Map();
  for(let output=0;output<n;output++)for(const [monomial,coefficient] of Q[output]){
    const ids=monomial.split(",").map(Number),params=ids.filter(i=>i>=2*n).map(i=>i-2*n);
    if(params.length!==2)throw Error("parameter degree");
    const column=pairs.findIndex(([i,j])=>i===params[0]&&j===params[1]);
    const key=[output,...ids.filter(i=>i<2*n)].join(",");
    if(!rows.has(key))rows.set(key,Array(pairs.length).fill(0n));
    rows.get(key)[column]+=coefficient;
  }
  return {keys:[...rows.keys()],rows:[...rows.values()],pairs};
}

function determinant(matrix){const a=matrix.map(r=>r.map(BigInt));let old=1n,sign=1n;for(let k=0;k<a.length-1;k++){let p=k;while(p<a.length&&!a[p][k])p++;if(p===a.length)return 0n;if(p!==k){[a[p],a[k]]=[a[k],a[p]];sign=-sign}const pivot=a[k][k];for(let i=k+1;i<a.length;i++)for(let j=k+1;j<a.length;j++){const z=pivot*a[i][j]-a[i][k]*a[k][j];if(z%old)throw Error('division');a[i][j]=z/old}for(let i=k+1;i<a.length;i++)a[i][k]=0n;old=pivot}return sign*a.at(-1).at(-1)}
function independentRows(A,p=1009){const pivots=new Map,indices=[],mod=x=>(x%p+p)%p,inv=x=>{let y=1;while(mod(x*y)!==1)y++;return y};for(const[index,row]of A.entries()){let r=row.map(x=>mod(Number(x%BigInt(p))));for(let j=0;j<r.length;j++)if(r[j]){if(pivots.has(j)){const v=r[j],a=pivots.get(j);r=r.map((x,k)=>mod(x-v*a[k]));}else{const v=inv(r[j]);pivots.set(j,r.map(x=>mod(x*v)));indices.push(index);break;}}}return indices;}
function gcdInteger(a,b) {
  a=a<0n?-a:a;b=b<0n?-b:b;
  while(b!==0n)[a,b]=[b,a%b];
  return a;
}
function rational(numerator,denominator=1n) {
  if(denominator===0n)throw Error("zero denominator");
  if(denominator<0n){numerator=-numerator;denominator=-denominator;}
  const divisor=gcdInteger(numerator,denominator);
  return[numerator/divisor,denominator/divisor];
}
const subtract=(a,b)=>rational(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
const multiplyRational=(a,b)=>rational(a[0]*b[0],a[1]*b[1]);
const divideRational=(a,b)=>rational(a[0]*b[1],a[1]*b[0]);
function rationalKernel(integerMatrix) {
  const columnCount=integerMatrix[0].length;
  const matrix=integerMatrix.map(row=>row.map(value=>rational(value)));
  const pivots=[];
  let nextRow=0;
  for(let column=0;column<columnCount;column++){
    let pivot=nextRow;
    while(pivot<matrix.length&&matrix[pivot][column][0]===0n)pivot++;
    if(pivot===matrix.length)continue;
    [matrix[pivot],matrix[nextRow]]=[matrix[nextRow],matrix[pivot]];
    const leading=matrix[nextRow][column];
    matrix[nextRow]=matrix[nextRow].map(value=>divideRational(value,leading));
    for(let row=0;row<matrix.length;row++){
      if(row===nextRow||matrix[row][column][0]===0n)continue;
      const factor=matrix[row][column];
      matrix[row]=matrix[row].map((value,j)=>subtract(value,multiplyRational(factor,matrix[nextRow][j])));
    }
    pivots.push(column);nextRow++;
  }
  const kernel=[];
  for(let free=0;free<columnCount;free++){
    if(pivots.includes(free))continue;
    const vector=Array.from({length:columnCount},()=>[0n,1n]);
    vector[free]=[1n,1n];
    for(let row=0;row<pivots.length;row++)vector[pivots[row]]=[-matrix[row][free][0],matrix[row][free][1]];
    const denominator=vector.reduce((lcm,value)=>lcm/gcdInteger(lcm,value[1])*value[1],1n);
    let integers=vector.map(value=>value[0]*(denominator/value[1]));
    const divisor=integers.reduce(gcdInteger,0n);
    integers=integers.map(value=>value/divisor);
    for(const row of integerMatrix)
      if(row.reduce((sum,value,j)=>sum+value*integers[j],0n)!==0n)
        throw Error("exceptional null vector");
    kernel.push(integers.map(String));
  }
  return{rank:pivots.length,kernel};
}

const reports=[];
for(const [dimension,parameters] of [[1,1],[2,6],[3,7]]) {
  const data=coefficientMatrix(dimension,parameters);
  const selected=independentRows(data.rows);
  const result=rationalKernel(data.rows);
  if(dimension!==2) {
    if(result.rank!==data.pairs.length)throw Error("full rank failed");
    const exactDeterminant=determinant(selected.map(i=>data.rows[i]));
    if(exactDeterminant===0n)throw Error("zero coefficient minor");
    reports.push({
      dimension,parameters,row_count:data.rows.length,columns:data.pairs,
      rank:result.rank,selected_rows:selected,
      selected_row_labels:selected.map(i=>data.keys[i]),
      determinant:String(exactDeterminant)
    });
  }else{
    if(result.rank!==20||result.kernel.length!==1)throw Error("two-dimensional rank");
    const vector=result.kernel[0].map(BigInt);
    if(vector[0]*vector.at(-1)>=0n)throw Error("missing opposite diagonal signs");
    reports.push({
      dimension,parameters,row_count:data.rows.length,columns:data.pairs,
      rank:result.rank,kernel:result.kernel[0],
      row_labels:data.keys,
      opposite_diagonal_entries:[String(vector[0]),String(vector.at(-1))]
    });
  }
}
// In dimension two the seventh displayed field is dependent on the first six.
{
  const x=[variable(0),variable(1)],v=[variable(2),variable(3)];
  const s=dot(x,x),t=dot(v,v),z=x[1],u=v[1],r=dot(x,v);
  const relation=add(
    multiply(s,multiply(u,t)),
    scale(-1,multiply(s,multiply(u,multiply(u,u)))),
    scale(2,multiply(z,multiply(r,multiply(u,u)))),
    scale(-1,multiply(z,multiply(z,multiply(u,t)))),
    scale(-1,multiply(r,multiply(r,u)))
  );
  if(relation.size!==0)throw Error("two-dimensional Gram relation");
}
console.log(JSON.stringify({
  status:"passed",
  arithmetic:"exact sparse integer polynomials, rational elimination and integer determinants",
  field:"3*(a0*s*u*t+a1*s*u^3+a2*z*r*t+a3*z*r*u^2+a4*z^2*u*t+a5*z^2*u^3+a6*r^2*u)",
  variables:"s=|x|^2, t=|v|^2, z=<a,x>, u=<a,v>, r=<x,v>, |a|=1",
  reports
},null,2));
