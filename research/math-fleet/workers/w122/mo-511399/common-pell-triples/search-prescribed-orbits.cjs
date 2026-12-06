'use strict';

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
      for(let g=1;g<=Math.min(2*m,maximumG);g++){
        const num=g*g*A-4*m;
        if(!Number.isSafeInteger(num))throw Error("coefficient bound");
        if(num%denom)continue;
        const E=num/denom;
        if(E<=0||E>=A||gcd(A,E)!==1)continue;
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
  const mod=(v,p)=>(v%p+p)%p;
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

function jacobianWords(row, radius) {
  const {m,T,g,A,E,j}=Object.fromEntries(Object.entries(row).map(([k,v])=>[k,BigInt(v)]));
  const a=g*A,b=g*E,N=1n+2n*m*E,s=j<0n?-1n:1n;
  let P=1n,Q=1n;
  for(let i=0n;i<s*j;i++)[P,Q]=[N*P+s*a*Q,s*b*P+N*Q];
  const P1=N*P+a*Q,Q1=b*P+N*Q,u=(P*P-1n)/a,v=(P1*P1-1n)/a,w=N*u+P*Q;
  const C=(a+b+2n*(N+1n)*w)/g,reg=g*w/(m*E),D=A*E*C,B=A*E+A*C+E*C,F=A+E+C;
  const raw=[[0n,1n],[m,T*((N+1n)*P+a*Q)/2n],[g*u,P*Q*(u+w)],[g*v,P1*Q1*(v+w)],[reg,1n+C*reg]];
  const coeff=27n*(3n*D*F-B*B), constant=27n*(2n*B**3n-9n*B*D*F+27n*D*D);
  const points=raw.map(([x,y])=>[9n*D*x+3n*B,27n*D*y]);
  for(const [x,y] of points)if(y*y!==x*x*x+coeff*x+constant)throw Error("short curve transformation");
  const seen=new Set(raw.map(([x])=>x)),hits=[];let words=0,tests=0,infinities=0;
  function add(J, point, sign) {
    const [x,y0]=point,y=sign*y0;
    if(!J)return[x,y,1n];
    const [X,Y,Z]=J,Z2=Z*Z,H=x*Z2-X,R=y*Z*Z2-Y;
    if(H===0n){
      if(R!==0n||Y===0n)return null;
      const yy=Y*Y,S=4n*X*yy,M=3n*X*X+coeff*Z2*Z2,X3=M*M-2n*S;
      return[X3,M*(S-X3)-8n*yy*yy,2n*Y*Z];
    }
    const HH=H*H,HHH=HH*H,V=X*HH,X3=R*R-HHH-2n*V;
    return[X3,R*(V-X3)-Y*HHH,Z*H];
  }
  function record(n,d,word,translate) {
    tests++;
    if(d<0n){d=-d;n=-n}
    if(d<=0n||n<=0n||n%d!==0n)return;
    const x=n/d;
    if(!seen.has(x)){seen.add(x);hits.push({word:[...word],translate,x:x.toString()})}
  }
  function visit(J,word,last,priorSign) {
    if(word.length){
      words++;
      if(J){
        const Z2=J[2]*J[2],n=J[0]-3n*B*Z2,d=9n*D*Z2;
        record(n,d,word,0);
        for(const [U,V,W,label] of [[A,E,C,1],[E,A,C,2],[C,A,E,3]])
          record((U-V-W)*d-V*W*n,V*W*(d+U*n),word,label);
      }else infinities++;
    }
    if(word.length===radius)return;
    for(let i=last;i<points.length;i++){
      const signs=word.length===0?[1n]:i===last?[priorSign]:[1n,-1n];
      for(const s of signs)visit(add(J,points[i],s),[...word,Number(s)*(i+1)],i,s);
    }
  }
  visit(null,[],0,1n);
  return{row,radius,words,tests,infinities,hits};
}

function summarizeGroup(records) {
  return {
    models: records.length,
    words_modulo_negation: records.reduce((sum,row)=>sum+row.words,0),
    finite_torsion_translates_tested: records.reduce((sum,row)=>sum+row.tests,0),
    words_at_infinity: records.reduce((sum,row)=>sum+row.infinities,0),
    models_with_extra_inputs: records.filter(row=>row.hits.length).length
  };
}

function squareProductSeeds(row){
  const {A,E,m}=row,N=1+2*m*E,D=Math.abs(E-A);
  const primes=[];let t=D;
  for(let p=2;p*p<=t;p++)if(t%p===0){primes.push(p);do{t/=p}while(t%p===0)}
  if(t>1)primes.push(t);
  let divisors=[1];for(const p of primes)divisors=divisors.concat(divisors.map(s=>s*p));
  const seeds=[];
  for(const d of divisors){
    const den=2*E*d,num=D*(N+1);let bound=Math.floor(Math.sqrt(num/den));
    if(!Number.isSafeInteger(num)||!Number.isSafeInteger(den*(bound+1)**2))throw Error('integer range');
    if(den*(bound+1)**2<=num||den*bound**2>num)throw Error('sqrt bound');
    for(let p=0;p<=bound;p++){
      if((d*p*p-1)%A!==0)continue;
      const x=(d*p*p-1)/A,y=(1+E*x)/d;
      if(!Number.isSafeInteger(y)||y<0)continue;
      const q=Math.floor(Math.sqrt(y));if(q*q===y)seeds.push({d,p,q,x});
    }
  }
  return {squarefree_divisors:divisors.length,seeds};
}

function orbitRoots(row,bound){
  const {m,g,A,E,j}=Object.fromEntries(Object.entries(row).map(([k,v])=>[k,BigInt(v)]));
  const a=g*A,b=g*E,N=1n+2n*m*E;
  function at(k){
    let h=k<0n?-k:k, n=N,s=k<0n?-1n:1n, p=1n,q=1n;
    while(h){if(h%2n)[p,q]=[n*p+a*s*q,b*s*p+n*q];h/=2n;if(h)[n,s]=[2n*n*n-1n,2n*n*s];}
    return[p,q];
  }
  const [p,q]=at(j),u=(p*p-1n)/a, rawC=a+b+2n*(N+1n)*(N*u+p*q);
  const [p1]=at(j+1n),marks=new Set([m,g*u,g*(p1*p1-1n)/a,g*(N*u+p*q)/(m*E)]);
  let candidates=[];for(let k=-bound;k<=bound;k++)if(k!==0&&k!==Number(j)&&k!==Number(j+1n))candidates.push(k);
  const initial=candidates.length;let sieveCount=0,pmax=0;
  for(let prime=3;prime<=1201&&candidates.length;prime+=2){
    let isPrime=true;for(let v=3;v*v<=prime;v+=2)if(prime%v===0){isPrime=false;break}
    if(!isPrime)continue;
    const mod=BigInt(prime), cc=Number(rawC%mod);if(cc===0)continue;
    const nn=Number(N%mod),coeff=(4*nn*nn-2+2*prime)%prime, source=Number(2n*(a+b)%mod);
    const init=Number((a+b+2n*N)%mod),ok=[],squares=new Uint8Array(prime);
    for(let x=0;x<prime;x++)squares[x*x%prime]=1;
    let x=0,y=init;
    do{ok.push(squares[(1+cc*x)%prime]);[x,y]=[y,(coeff*y+source+prime-x)%prime];if(ok.length>prime*prime+1)throw Error("period");}while(x!==0||y!==init);
    candidates=candidates.filter(k=>ok[(k%ok.length+ok.length)%ok.length]);
    sieveCount++;pmax=prime;
  }
  const hits=[];
  for(const k of candidates){
    const [p]=at(BigInt(k)),v=(p*p-1n)/a,t=1n+rawC*v;
    let z=1n<<BigInt(Math.ceil(t.toString(2).length/2));while(true){const y=(z+t/z)/2n;if(y>=z)break;z=y}
    if(z*z===t)hits.push({k,existing:marks.has(g*v),digits:(g*v).toString().length});
  }
  return{row,bound,indices_after_removing_zero_and_two_adjacent:initial,primes_used:sieveCount,last_prime:pmax,final_positions:candidates,verified:hits};
}

const bounds = {minimumMark:5,maximumMark:501,maximumT:3500,maximumG:1002,maximumIndex:256};
const population = scanPrimitiveSmallIndices(bounds);
const results = scanExtraMarks(population.candidates, 5000000);
const smaller = JSON.parse(require('node:fs').readFileSync(require('node:path').join(__dirname,'prescribed-nonsquare-inputs.json'),'utf8')).models.map(row=>row.parameters);
const smallGroup = smaller.map(row=>jacobianWords(row,Math.abs(row.j)<=200?5:3));
const largeGroup = results.models.map(({parameters:row})=>jacobianWords(row,Math.abs(row.j)<=100?5:3));
const allRows = [...smaller,...results.models.map(row=>row.parameters)];
const pairMap = new Map();
for(const row of allRows){
  const key = row.A+','+row.E;
  if(!pairMap.has(key)){
    const result = squareProductSeeds(row);
    if (JSON.stringify(result.seeds)!==JSON.stringify([{d:1,p:1,q:1,x:0}])) throw Error("another binary-product orbit");
    pairMap.set(key,{A:row.A,E:row.E,N:1+2*row.m*row.E,...result});
  }
}
const orbitTests = allRows.map(row=>orbitRoots(row,1000000));
if(orbitTests.some(test=>test.final_positions.length!==0))throw Error("unexpected surviving third-factor index");
const receipt = {
  binary_product_pair_reductions:[...pairMap.values()], signed_index_orbits:orbitTests,
  prescribed_larger_input_search: {
    bounds, primitive_parameter_triples:population.primitive_parameter_triples,
    candidate_indices:population.candidates.length, ...results
  },
  shorter_side_group:summarizeGroup(smallGroup), longer_side_group:summarizeGroup(largeGroup),
  smaller_input_models:smallGroup, larger_input_models:largeGroup
};
process.stdout.write(JSON.stringify(receipt,null,2)+'\n');
