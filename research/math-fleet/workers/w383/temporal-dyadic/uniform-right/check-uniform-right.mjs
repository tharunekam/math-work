import { readFileSync } from 'node:fs';
function eastAutomaton(width,limit=10000){
 const n=2**width,mask=n-1,all=(1n<<BigInt(n))-1n;
 const target=Array.from({length:3},()=>Array(n).fill(0n));
 for(let s=0;s<n;s++)for(let q=0;q<3;q++){
   const b=Number(q===2);
   if(q<2&&(s&1)!==q)continue;
   for(let r=0;r<2;r++){const next=(((s<<1)|b)^(s|((s>>>1)|(r<<(width-1)))))&mask;target[q][s]|=1n<<BigInt(next);}
 }
 const sets=[all],id=new Map([[all,0]]),edges=[];
 for(let i=0;i<sets.length;i++){
   const row=[];for(let q=0;q<3;q++){
     let t=0n;for(let s=0;s<n;s++)if((sets[i]>>BigInt(s))&1n)t|=target[q][s];
     if(t && !id.has(t)){if(sets.length>=limit)throw Error("subset limit "+limit);id.set(t,sets.length);sets.push(t);}
     row.push(t?id.get(t):-1);
   }edges.push(row);
 }
 return {width,states:sets.map(s=>s.toString(16)),edges};
}

function verifyCertificates(cert){
 const graph=eastAutomaton(cert.width);
 if(graph.edges.length!==cert.states)throw Error("reachable state count");
 const reports=[];
 for(const {a,b,M,Q,p,q,weights} of cert.certificates){
  if(weights.length!==graph.edges.length||weights.some(x=>!Number.isSafeInteger(x)||x<1))throw Error("invalid weights");
  const A=BigInt(a),B=BigInt(b), v=weights.map(BigInt);
  let minSlack=null;
  graph.edges.forEach(([i,j,k],s)=>{
   const u=B*((v[i]||0n)+(v[j]||0n))+A*(v[k]||0n);
   const slack=BigInt(M)*v[s]-BigInt(Q)*u;
   if(slack<0n)throw Error("transfer inequality failed at state "+s);
   if(minSlack===null||slack<minSlack)minSlack=slack;
  });
  const lhs=BigInt(M)**BigInt(q);
  const rhs=(2n*BigInt(Q))**BigInt(q)*A**BigInt(p)*B**BigInt(q-p);
  if(lhs>=rhs)throw Error("rate bound");
  reports.push({a,b,M,Q,p,q,stateInequalities:graph.edges.length,minimumSlack:minSlack.toString(),
    powerRatioUpperPPB:Number((1000000000n*lhs+rhs-1n)/rhs)});
 }
 return reports;
}
function westDecode(letters,last){
 const n=letters.length, initial=[];
 let prior=[...letters.map(q=>+(q===2)),last];
 let west=letters.map((q,t)=>prior[t+1]^Number(q!==0));
 if(n) initial.push(west[0]);
 for(let h=2;h<=n;h++){
  const row=west.slice(0,-1).map((s,i)=>west[i+1]^(s|prior[i]));
  initial.push(row[0]);prior=west;west=row;
 }
 return initial;
}
function brute(N,graph) {
 const seeds=2**(2*N+1),mask=seeds-1;
 const observed=new Set();
 for(let seed=0;seed<seeds;seed++){
   let row=seed, state=0,letters=[],label=0;
   for(let t=0;t<N;t++){
    const b=(row>>N)&1, e=(row>>(N+1))&1, q=b?2:e;
    letters.push(q);label=3*label+q;state=graph.edges[state][q];
    if(state<0)throw Error("real word rejected");
    row=(((row<<1)^(row|(row>>>1)))&mask);
   }
   const last=(row>>N)&1;
   westDecode(letters,last).forEach((v,i)=>{if(v!==((seed>>(N-1-i))&1))throw Error("lateral inverse");});
   observed.add(label);
 }
 return {N,physicalSeeds:seeds,distinctEffectiveWords:observed.size};
}

const cert=JSON.parse(readFileSync(new URL('./bounds.json',import.meta.url),'utf8'));
const graph=eastAutomaton(cert.width);
console.log(JSON.stringify({stateCount:graph.edges.length,certificates:verifyCertificates(cert),physicalWindows:Array.from({length:9},(_,i)=>brute(i+1,graph))},null,2));
