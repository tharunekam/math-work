"use strict";

// Verify the bounded nonsquare-height specialization search in PrescribedFixedFour.md.

function scanPrimitiveSmallIndices(bounds) {
  function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
  const {minimumMark,maximumMark,maximumT,maximumG,maximumIndex}=bounds;
  const candidates=[];
  let families=0;
  for(let m=minimumMark|1;m<=maximumMark;m+=2){
    if(Math.floor(Math.sqrt(m))**2===m||(m%3===0&&m%9!==0)) continue;
    const denom=4*m*m;
    for(let T=2;T<=maximumT;T++){
      if((T*T-1)%m)continue;
      const A=(T*T-1)/m;
      for(let g=2*m+1;g<=maximumG;g++){
        const num=g*g*A-4*m;
        if(!Number.isSafeInteger(num))throw Error("coefficient bound");
        if(num%denom)continue;
        const E=num/denom;
        if(E<=A||gcd(A,E)!==1)continue;
        families++;
        const L=m*E, k=L/gcd(g,L);
        const D=(g*A+(g%m)*E)%k;
        if(4*k>Number.MAX_SAFE_INTEGER)throw Error("modular bound");
        const dd=(2*D)%k;
        let pos=1%k, neg=pos, up=(dd+2)%k,down=(k-2%k)%k;
        for(let i=1;i<=maximumIndex;i++){
          pos=(pos+up)%k;neg=(neg+down)%k;
          if(pos===0)candidates.push({m,T,g,A,E,j:i});
          if(i>1&&neg===0)candidates.push({m,T,g,A,E,j:-i});
          up=(up+dd)%k;down=(down+dd)%k;
        }
      }
    }
  }
  return {bounds,primitive_parameter_triples:families,candidates};
}

function scanExtraMarks(candidates, maximumX) {
  const primes=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127];
  function gcd(a,b){while(b){const r=a%b;a=b;b=r}return a<0n?-a:a}
  function squareRoot(n) {
    if (n<0n) return null;
    if(n<2n)return n;
    let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
    while(true){const b=(a+n/a)/2n;if(b>=a)return a*a===n?a:null;a=b}
  }
  const models=[];
  for(const row of candidates){
    const {m,T,g,A,E,j}=Object.fromEntries(Object.entries(row).map(([k,v])=>[k,BigInt(v)]));
    const a=g*A,b=g*E,N=1n+2n*m*E;
    let P=1n,Q=1n;
    const sign=j<0n?-1n:1n;
    for(let n=0n;n<sign*j;n++)[P,Q]=[N*P+sign*a*Q,sign*b*P+N*Q];
    const P1=N*P+a*Q,Q1=b*P+N*Q,u=(P*P-1n)/a,v=(P1*P1-1n)/a,w=N*u+P*Q;
    const rawC=a+b+2n*(N+1n)*w;
    if(rawC<=0n||gcd(gcd(a,b),rawC)!==g||g*w%(m*E))continue;
    const C=rawC/g,marks=[m,g*u,g*v,g*w/(m*E)];
    if(marks.some(x=>x<=0n)||new Set(marks).size!==4)continue;
    const F=x=>(1n+A*x)*(1n+E*x)*(1n+C*x);
    const twiceFixedRoot = T*((N+1n)*P+a*Q);
    if (twiceFixedRoot%2n) throw Error("fixed root denominator");
    const expectedRoots = [twiceFixedRoot/2n, P*Q*(u+w), P1*Q1*(v+w), 1n+C*marks[3]];
    for (let k=0;k<marks.length;k++) {
      if (F(marks[k]) !== expectedRoots[k]**2n) throw Error("incorrect marked point");
    }
    const filters=primes.map(p=>{
      const n=BigInt(p),aa=Number(A%n),bb=Number(E%n),cc=Number(C%n);
      const squares=new Set(Array.from({length:p},(_,x)=>x*x%p));
      const allowed=Uint8Array.from({length:p},(_,x)=>squares.has(((1+aa*x)%p)*((1+bb*x)%p)*((1+cc*x)%p)%p)?1:0);
      let count=0;for(const y of allowed)count+=y;
      return{p,allowed,count};
    }).sort((x,y)=>x.count/x.p-y.count/y.p);
    let survivors=0;
    const extra=[];
    for(let x=1;x<=maximumX;x++){
      if(!filters.every(f=>f.allowed[x%f.p]))continue;
      survivors++;
      const y=BigInt(x);if(marks.includes(y))continue;
      const root=squareRoot(F(y));
      if(root!==null)extra.push({x,y:root.toString()});
    }
    models.push({parameters:row,third_coefficient_digits:C.toString().length,
      regular_and_adjacent_are_distinct:true,small_root_survivors:survivors,extra});
  }
  return{maximum_input:maximumX,moduli:primes,models};
}

const bounds = {minimumMark:5, maximumMark:305, maximumT:500,
  maximumG:11000, maximumIndex:2048};
const parameters = scanPrimitiveSmallIndices(bounds);
const verified = scanExtraMarks(parameters.candidates, 5000000);
const models = verified.models;
const checked = {
  scope: "Nonsquare prescribed heights and primitive coefficient pairs in the standard Pell orbit",
  bounds,
  normalized_inputs_through: verified.maximum_input,
  square_sieving_primes: verified.moduli,
  primitive_parameter_triples: parameters.primitive_parameter_triples,
  candidate_indices: parameters.candidates.length,
  four_mark_models: models.length,
  parameter_triples_with_four_marks: new Set(models.map(x =>
    [x.parameters.m,x.parameters.T,x.parameters.g].join(","))).size,
  survivors_of_modular_filters: models.reduce((n,x) => n+x.small_root_survivors,0),
  maximum_third_coefficient_digits: Math.max(...models.map(x => x.third_coefficient_digits)),
  models_with_extra_inputs: models.filter(x => x.extra.length).length,
  models
};
console.log(JSON.stringify(checked, null, 2));
