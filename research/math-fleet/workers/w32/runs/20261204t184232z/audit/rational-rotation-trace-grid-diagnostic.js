function rotationDiagnostic(L) {
 const upto=2*L-1;
 const p5=[1n]; for(let j=1;j<=6*L;j++)p5.push(p5[j-1]*5n);
 const trace=[2n]; let re=1n,im=0n;
 for(let t=1;t<=upto;t++){const nr=3n*re-4n*im; im=4n*re+3n*im;re=nr;trace.push(2n*re);}
 const C=[{a:1n,e:0,traceIndex:null}];
 for(let t=1;t<=upto;t++)if(trace[t]>=p5[t]&&trace[t]<2n*p5[t])C.push({a:trace[t],e:t,traceIndex:t});
 const palette=new Map();let labels=0,maxMultiplicity=0,pinnedVerified=0;
 function value(c,d,t) {
   let e=Math.max(2*c.e,2*d.e,c.e+d.e+t);
   let n=c.a*c.a*p5[e-2*c.e]+d.a*d.a*p5[e-2*d.e]-c.a*d.a*trace[t]*p5[e-c.e-d.e-t];
   if(n<=0n)throw new Error("Nonpositive distance");
   while(e>0&&n%5n===0n){n/=5n;e--;}
   return n.toString()+"@"+e;
 }
 for(let t=1;t<=upto;t++)for(let i=0;i<C.length;i++)for(let j=i;j<C.length;j++){
  const key=value(C[i],C[j],t);const count=(palette.get(key)||0)+1;palette.set(key,count);labels++;maxMultiplicity=Math.max(maxMultiplicity,count);
 }
 for(const c of C)if(c.traceIndex!==null){if(value(C[0],c,c.traceIndex)!=="1@0")throw new Error("Pinned identity failed");pinnedVerified++;}
 return {L,r:C.length,n:C.length*L,trace_indices:C.slice(1).map(c=>c.traceIndex),labels,distinct_squared_distances:palette.size,max_label_multiplicity:maxMultiplicity,pinned_radius_one_identities:pinnedVerified,distinct_over_n:palette.size/(C.length*L)};
}

function formalRotationDiagnostic(L) {
 const upto=2*L-1,p5=[1n];for(let j=1;j<=6*L;j++)p5.push(p5[j-1]*5n);
 const trace=[2n];let re=1n,im=0n;
 for(let t=1;t<=upto;t++){const nr=3n*re-4n*im;im=4n*re+3n*im;re=nr;trace.push(2n*re);}
 const C=[{a:1n,e:0,idx:null}];for(let t=1;t<=upto;t++)if(trace[t]>=p5[t]&&trace[t]<2n*p5[t])C.push({a:trace[t],e:t,idx:t});
 const actualToFormal=new Map(),allFormal=new Set();let exceptionalKeys=0;const examples=[];
 const cp=c=>c.idx===null?[[0,1]]:[[c.idx,1],[-c.idx,1]];
 function fkey(c,d,t){const a=new Map();function add(k,v){a.set(k,(a.get(k)||0)+v);}
 for(const [j,x]of cp(c))for(const[k,y]of cp(c))add(j+k,x*y);
 for(const [j,x]of cp(d))for(const[k,y]of cp(d))add(j+k,x*y);
 for(const [j,x]of cp(c))for(const[k,y]of cp(d)){add(j+k+t,-x*y);add(j+k-t,-x*y);}
 return [...a.entries()].filter(([k,v])=>v!==0).sort((a,b)=>a[0]-b[0]).map(([k,v])=>k+":"+v).join(",");
 }
 function akey(c,d,t){let e=Math.max(2*c.e,2*d.e,c.e+d.e+t);let n=c.a*c.a*p5[e-2*c.e]+d.a*d.a*p5[e-2*d.e]-c.a*d.a*trace[t]*p5[e-c.e-d.e-t];while(e>0&&n%5n===0n){n/=5n;e--;}return n+"@"+e;}
 for(let t=1;t<=upto;t++)for(let i=0;i<C.length;i++)for(let j=i;j<C.length;j++){
 const fk=fkey(C[i],C[j],t),ak=akey(C[i],C[j],t);allFormal.add(fk);
 const old=actualToFormal.get(ak);
 if(old===undefined)actualToFormal.set(ak,{fk,label:[t,C[i].idx,C[j].idx]});
 else if(old.fk!==fk){exceptionalKeys++;if(examples.length<3)examples.push({old:old.label,new:[t,C[i].idx,C[j].idx],difference:[old.fk,fk]});}
 }
 return{L,r:C.length,actualCard:actualToFormal.size,formalCard:allFormal.size,exceptionalLabels:exceptionalKeys,examples};
}

const numericalResults=[4,8,16,32,64].map(rotationDiagnostic);
const formalResults=[16,32,64].map(formalRotationDiagnostic);
console.log(JSON.stringify({numericalResults,formalResults},null,2));
