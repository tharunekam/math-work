const fs=require('fs');
const data=JSON.parse(fs.readFileSync(__dirname+'/subperiod-coupling.json','utf8'));
function replay(data){
 let total=0,coreChecks=0,localChecks=0,witness=0,rows=[];
 function multiply([a,b],[c,d]){return [a*c-b*d,a*d+b*c]}
 function N([a,b]){return a*a+b*b}
 for(const c of data.results){
  let seed=data.seeds[c.seedIndex],Q=BigInt(c.Q),T=BigInt(c.T),q=BigInt(c.q),t=BigInt(c.t),s=c.s,m=c.m,ks=c.ks.map(BigInt),F=seed.factors.map(a=>a.map(BigInt)),S=Q*Q,W=Q*q;
  let U=Array.from({length:m},(_,h)=>F.reduce((z,[a,b],i)=>multiply(z,[a,(h&(1<<i))?b:-b]),[1n,0n]));
  let X=[],Y=[],A=[],B=[];
  for(let h=0;h<m;h++){
   let [x,y]=seed.xy[h].map(BigInt),u=x+y,d=x-y;
   X[h]=ks.map(k=>k*(t*u+d)/2n);Y[h]=ks.map(k=>k*(t*u-d)/2n);
   for(let j=0;j<s;j++)X[h].push((x%S+S)%S+BigInt(j)*S);
   let [a,b]=U[h];
   for(let x of X[h])A.push([q*(a*x-b*q),q*(b*x+a*q)]);
   for(let y of Y[h])for(let sg of [1n,-1n])B.push([a*(q-2n)*y-b*(q*q+sg*2n*T*y),b*(q-2n)*y+a*(q*q+sg*2n*T*y)]);
  }
  const n0=A.length;let [a,b]=F.reduce((z,[a,b])=>multiply(z,multiply([a,-b],[a,-b])),multiply([1n,-T],[1n,-T]));
  A.push([a,b]);B.push([-a,b]);
  let full=new Set(),core=new Set(),loc=new Set(),extra=new Set(),common=new Set(),coeff=new Set(),expected=4*m*(m-1)*s*s+2*m*s*s-(m-1)*s;
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
    let [a,b]=A[i],[c,d]=B[j],direct=N([a-c,b-d]);full.add(direct);total++;
    if(i<n0&&j<n0){
      let h=Math.floor(i/(2*s)),g=Math.floor(j/(2*s)),x=X[h][i%(2*s)],k=Math.floor((j%(2*s))/2),y=Y[g][k],sigma=j%2===0?1n:-1n;
      let [a,b]=U[h],[c,d]=U[g],R=a*c+b*d,I=b*c-a*d;
      let P=2n*(Q-R)*q**3n+2n*I*q*q*(y-x)+q*(Q*(x*x+y*y)-2n*R*x*y-4n*I*y)+4n*R*x*y+4n*sigma*T*((Q-R)*q*y-I*x*y);
      if(q*P!==direct)throw Error("cross polynomial mismatch");core.add(direct);coreChecks++;
      if(h===g){loc.add(direct);localChecks++;
       if(i%(2*s)===k&&k<s){common.add(direct);witness++}
       if(i%(2*s)===s&&j%2===0){extra.add(direct);let [xx,yy]=seed.xy[h].map(BigInt),a=ks[k]*(xx+yy)/2n,b=-ks[k]*(xx-yy)/2n;let T0=BigInt(seed.T0);coeff.add([T0*T0*a*a,-2n*T0*T0*a*(x-b),2n*a*(x+b)].join(","))}
      }
    }
  }
  if(full.size!==c.K||core.size!==c.coreK||loc.size!==c.localK||common.size!==s||core.size!==expected||extra.size<Math.ceil(m*s/2)||coeff.size<Math.ceil(m*s/2))throw Error("replay mismatch");
  rows.push({n:c.n,K:full.size,coreK:core.size,localK:loc.size,commonLabels:common.size,fixedExtraActual:extra.size,fixedExtraCoefficientClasses:coeff.size,observedCoreFormula:expected});
 }
 return {total,coreChecks,localChecks,witness,rows}
}
console.log(JSON.stringify(replay(data),null,2));
