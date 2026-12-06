"use strict";

function check(ok, context) { if (!ok) throw Error(context); }
function prod(start, len) {
  let result=1n;
  for (let j=0;j<len;++j) result *= BigInt(start+j);
  return result;
}
function moment(d, exponents) {
  let row=Array(exponents.length+1).fill(1n);
  for (const e of exponents) {
    const w=1n<<BigInt(e);
    row=row.slice(0,-1).map((v,j)=>v+BigInt(d+j)*w*row[j+1]);
  }
  return row[0];
}
function sum(values) { return values.reduce((a,b)=>a+b,0); }
function sign(x) { return x<0n?-1:x>0n?1:0; }
function exponentBudget(w,d) {
  const q=Math.abs(d), y=Math.floor((w-q)/2);
  return -2*q+y*(w-1)-y*(y-1)/2-(y+q)*(y+q-1)/2+(d<=0?2:0);
}
function solveCores(A,B) {
  const statistics={orders:0,nodes:0,probes:0,hits:0}, a=A.length, b=B.length;
  const changed=[...A,...B];
  check(new Set(changed).size===changed.length,"exclusive inputs");
  if (!changed.length || a%2!==b%2 || a===b+2) return statistics;
  const R=Math.min(...changed)-1;
  if (R<1) return statistics;
  const banned=new Set(changed);
  const dir=Math.sign(a-b-2), g=Math.abs(a-b-2), p0=Math.min(a,b+2);
  const D=sum(A)-sum(B), budget=dir<0?D+2:-D;
  if (budget<=0) return statistics;
  const ceiling=1n<<BigInt(budget);
  function diff(H) {
    return sign(moment(1,[...A,...H])-moment(3,[...B,...H]));
  }
  function search(H,k) {
    ++statistics.nodes;
    if (!k) { if (!diff(H)) ++statistics.hits; return; }
    const limit=sign(prod(1,k)*moment(1+k,[...A,...H])
      -prod(3,k)*moment(3+k,[...B,...H]));
    if (dir*limit<=0) return;
    function admissible(start) {
      const marks=[];
      for (let j=start;marks.length<k;++j) if (!banned.has(j)) marks.push(j);
      return marks;
    }
    const first=H[H.length-1]+1;
    let cut=first;
    for (;;) {
      ++statistics.probes;
      if (dir*diff([...H,...admissible(cut)])>0) break;
      cut=2*cut;
    }
    for (let e=first;e<cut;++e) if (!banned.has(e)) search([...H,e],k-1);
  }
  for (let h=1;prod(h+p0+1,g)<ceiling;++h) if ((h+a)%2===1) {
    ++statistics.orders;
    search([R],h-1);
  }
  return statistics;
}

function abs(x){return x<0n?-x:x;}
function floorRootPow2(J,g) {
  let x=1n<<BigInt(Math.ceil(J/g)), G=BigInt(g), K=1n<<BigInt(J);
  for (;;) {
    const y=((G-1n)*x+K/x**(G-1n))/G;
    if(y>=x)return x;
    x=y;
  }
}
function dyadicDisjoint(w,R,p,g,P,K) {
  const q=p+BigInt(g), scale=1n<<BigInt(w+R);
  const x=p*(P-K)*scale;
  let mod=x%K; if(mod<0n)mod+=K;
  const dist=mod<K-mod?mod:K-mod;
  // dist/K > scale*( |qK-pP|/(qK) + 1/(p-1) + pP/(K*q*(q-1)) ).
  const D=q*(q-1n)*(p-1n);
  const E=abs(q*K-p*P)*(q-1n)*(p-1n)+K*q*(q-1n)+p*P*(p-1n);
  const M=1n<<BigInt(R);
  if (p*abs(P-K)*D*M >= K*D+E*M) return true;
  return dist*D>scale*E;
}
function refinedSpan(w) {
  const counts={powerRows:0,candidateOrders:0,minimumPass:0,gridTests:0,unresolved:0};
  const open=[];
  for(let d=-w;d<=w;++d) {
    if(d%2||d===2)continue;
    const g=Math.abs(d-2), B=exponentBudget(w,d), maxJ=B-1;
    const cutoff=g===2?(1n<<1001n):g<=20?(1n<<100n):BigInt(2001-g);
    if(B<=0||(1n<<BigInt(B))<=(cutoff+1n)**BigInt(g))continue;
    for(let J=1;J<=maxJ;++J) {
      const K=1n<<BigInt(J);
      if(K<=cutoff**BigInt(g))continue;
      ++counts.powerRows;
      const top=floorRootPow2(J,g);
      for(let p=top-BigInt(g);p<=top;++p) {
        if(p<=cutoff||!(p%2n))continue;
        const c=p+(d>2?BigInt(g):0n);
        if(c%3n===1n)continue;
        ++counts.candidateOrders;
        const P=Array.from({length:g},(_,i)=>p+1n+BigInt(i)).reduce((a,b)=>a*b,1n);
        const mmax=(2n*(P>K?P:K)-1n)/(p*abs(P-K));
        if(mmax<2n)continue;
        ++counts.minimumPass;
        for(let R=1;(1n<<BigInt(R))<=mmax;++R) {
          if(Math.abs(d)*(R-1)+J>maxJ)continue;
          if(R>=14 && p+BigInt(g)<=13333333n)continue;
          ++counts.gridTests;
          if(!dyadicDisjoint(w,R,p,g,P,K)) {
            open.push([d,J,p.toString(),R]); ++counts.unresolved;
          }
        }
      }
    }
  }
  return {w,counts,open};
}function maxCost(k,w,d) {
  const L=w-k;
  const minus=Math.floor((L-d)/2),plus=minus+d;
  return plus*w-plus*(plus-1)/2-minus*(k+1)-minus*(minus-1)/2;
}
function residualProof(w,row,nodeLimit=2000000){
 const [d,J,ps,R]=row, p=BigInt(ps), g=Math.abs(d-2), q=p+BigInt(g), orient=d<=0?1:-1;
 const K=1n<<BigInt(J),P=Array.from({length:g},(_,i)=>p+1n+BigInt(i)).reduce((a,b)=>a*b,1n);
 const psOrder=d<=0?p:q, ptOrder=d<=0?q:p;
 const totalDelta=orient*J-1, maxE=R+w, scale=1n<<BigInt(maxE+50), mask=(1n<<BigInt(maxE+1))-1n;
 const deg=18, dualDeg=Math.ceil(Math.sqrt(2*(maxE+1)))+1;
 let nodes=0,furthest=0,open=0,budget=false;
 function initial(order) {
   const lo=Array(deg+1).fill(scale),hi=Array(deg+1).fill(scale),sym=Array(dualDeg+1).fill(0n);
   hi[deg]=scale+(scale+order-BigInt(deg)-2n)/(order-BigInt(deg)-1n);
   sym[0]=1n;
   return {lo,hi,sym};
 }
 function add(A,e,order) {
   const lo=A.lo.slice(),hi=A.hi.slice(),sym=A.sym.slice();
   for(let j=0;j<deg;++j){
     const den=(order-BigInt(j))<<BigInt(e);
     lo[j]+=A.lo[j+1]/den; hi[j]+=(A.hi[j+1]+den-1n)/den;
   }
   for(let j=1;j<=dualDeg;++j)sym[j]=(sym[j]+(A.sym[j-1]<<BigInt(e)))&mask;
   return {lo,hi,sym};
 }
 const fact1=Array(dualDeg+1),fact3=Array(dualDeg+1);
 fact1[0]=fact3[0]=1n;
 for(let i=1;i<=dualDeg;++i){fact1[i]=(fact1[i-1]*BigInt(i))&mask;fact3[i]=(fact3[i-1]*BigInt(i+2))&mask;}
 function value(sym,coef){let x=0n;for(let i=0;i<=dualDeg;++i)x+=sym[i]*coef[i];return x&mask;}
 function visit(e,A,B,dc,ds) {
   if(budget)return;
   ++nodes; if(nodes>nodeLimit){budget=true;return;}furthest=Math.max(furthest,e);
   const rd=d-dc;
   if(Math.abs(rd)>maxE-e)return;
   const needed=totalDelta-ds-rd*R;
   if(needed>maxCost(e-R,w,rd)||needed< -maxCost(e-R,w,-rd))return;
   const U=orient===1?A:B,V=orient===1?B:A;
   const extraQ=((scale>>BigInt(e))+q-3n)/(q-2n),extraP=((scale>>BigInt(e))+p-3n)/(p-2n);
   if(K*U.lo[0]>P*(V.hi[0]+extraQ)||P*V.lo[0]>K*(U.hi[0]+extraP))return;
   if(e===maxE){++open;return;}
   const next=e+1,bit=Number(((value(A.sym,fact1)-value(B.sym,fact3))>>BigInt(next))&1n);
   const a1=add(A,next,psOrder),b1=add(B,next,ptOrder);
   visit(next,bit?a1:A,B,dc+bit,ds+next*bit);
   visit(next,bit?A:a1,b1,dc-bit,ds-next*bit);
 }
 visit(R,add(initial(psOrder),R,psOrder),add(initial(ptOrder),R,ptOrder),0,0);
 return {d,J,p:ps,R,nodes,furthest,open,budget};
}
function exactPrefix(w,row) {
  const [d,J,ps,R]=row, p=BigInt(ps),g=Math.abs(d-2),q=p+BigInt(g);
  const smallS=d<2, sign=smallS?1:-1;
  const K=1n<<BigInt(J), P=Array.from({length:g},(_,j)=>p+BigInt(j+1)).reduce((a,b)=>a*b,1n);
  const last=R+w, targetSum=sign*J-1;
  const initial=(1n<<BigInt(R));
  let nodes=0,furthest=0,open=0;
  function add(xs,e) {
    const y=1n<<BigInt(e);
    return xs.concat(0n).map((v,j)=>v+(j?xs[j-1]*y:0n));
  }
  function numeral(xs,start){
    let value=xs[0],factor=1n;
    for(let i=1;i<xs.length;++i){factor*=start+BigInt(i-1); value+=factor*xs[i];}
    return [value,factor*xs.at(-1)];
  }
  function recur(e,S,T,net) {
    ++nodes;furthest=Math.max(furthest,e);
    const remaining=d-(S.length-T.length),L=last-e;
    if(Math.abs(remaining)>L)return;
    // Largest positive exponent sum uses a maximum-cardinality selection at the top and subtractions at the bottom.
    function maxSum(r) {
      const y=Math.floor((L-r)/2),x=y+r;
      let top=0;
      for(let k=0;k<x;++k)top+=last-k;
      for(let k=0;k<y;++k)top-=e+1+k;
      return top;
    }
    if(targetSum-net>maxSum(remaining)||net-targetSum>maxSum(-remaining))return;
    const U=smallS?S:T,V=smallS?T:S;
    const [n1,d1]=numeral(U,p-BigInt(U.length)+2n);
    const [n2,d2]=numeral(V,q-BigInt(V.length)+2n);
    const diff=K*n1*d2-P*n2*d1;
    if(diff>0n && (diff<<BigInt(e))*q*(q-2n)>P*(q-1n)*d1*d2)return;
    if(diff<0n && ((-diff)<<BigInt(e))*p*(p-2n)>K*(p-1n)*d1*d2)return;
    if(e===last){++open;return;}
    const a=numeral(S,1n)[0],b=numeral(T,3n)[0],next=e+1;
    check(((a-b)% (1n<<BigInt(next)))===0n,"exact prefix");
    const toggle=Number(((a-b)>>BigInt(next))&1n),newS=add(S,next),newT=add(T,next);
    recur(next,toggle?newS:S,T,net+toggle*next);
    recur(next,toggle?S:newS,newT,net-toggle*next);
  }
  recur(R,[1n,initial],[1n,initial],0);
  return {d,J,p:ps,R,nodes,furthest,open};
}
function main() {
  const w=100, first=refinedSpan(w);
  const rows=[];
  let roundedNodes=0,exactNodes=0,highest=0;
  for (const row of first.open) {
    const interval=residualProof(w,row,200000);
    const exact=exactPrefix(w,row);
    check(!interval.budget && !interval.open && !exact.open,"unresolved frontier");
    roundedNodes+=interval.nodes; exactNodes+=exact.nodes;
    highest=Math.max(highest,interval.furthest,exact.furthest);
    rows.push([...row,interval.nodes,exact.nodes,interval.furthest,exact.furthest]);
  }
  const finiteCompletion={inputs:0,orders:0,nodes:0,probes:0,hits:0};
  for (let code=1;code<3**6;++code) {
    const A=[],B=[];
    for (let e=2,n=code;e<=7;++e,n=Math.floor(n/3)) {
      if (n%3===1) A.push(e); if (n%3===2) B.push(e);
    }
    const result=solveCores(A,B); ++finiteCompletion.inputs;
    for (const key of Object.keys(result)) finiteCompletion[key]+=result[key];
  }
  check(!finiteCompletion.hits,"common-completion validation");
  return {width:w,grid:first.counts,roundedNodes,exactNodes,highest,open:0,finiteCompletion,
    rowFields:["cardinalityDifference","dyadicExponent","smallerTerminalOrder","minimumExponent",
      "roundedNodes","exactNodes","roundedHighestExponent","exactHighestExponent"],rows};
}
if (!module.parent) process.stdout.write(JSON.stringify(main(),null,2)+"\n");
