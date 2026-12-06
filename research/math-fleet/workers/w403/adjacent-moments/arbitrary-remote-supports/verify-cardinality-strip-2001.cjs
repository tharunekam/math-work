'use strict';
const {replayLargePair}=require('../leading-term/large_order_prefix.cjs');

function bandLeading() {
 const f=[1n],bits=[1];for(let n=1;n<=4007;n++){f[n]=f[n-1]*BigInt(n);bits[n]=f[n].toString(2).length;}
 const heads=f.map((v,n)=>v>>BigInt(Math.max(0,bits[n]-90)));
 const cases=[], eligible=[0,0],outer=[0,0];
 for(let s=3;s<=4005;s+=2){
  if(s%3===1)continue;
  const minT=Math.max(3,s<=2001?2003:Math.floor(s/2)-1), maxT=Math.min(s<=2001?3999:2001,2*s-3);
  for(let t=minT+(minT%2===0?1:0);t<=maxT;t+=2){
   const q=t+2;if(s===q || s>=2*q||q>=2*s || Math.min(s,t)>2001 || Math.max(s,t)<=2001)continue;
   const direction=s>2001?0:1;eligible[direction]++;
   const p0=BigInt(s),q0=BigInt(q),ha=heads[s],hb=heads[q];
   for(let l=-1;l<=1;l++){
    const A=ha<<BigInt(Math.max(0,l)),Au=(ha+1n)<<BigInt(Math.max(0,l));
    const B=hb<<BigInt(Math.max(0,-l)),Bu=(hb+1n)<<BigInt(Math.max(0,-l));
    if(A*(q0-1n)>Bu*q0||B*(p0-1n)>Au*p0)continue;
    const diff=bits[q]-bits[s]-1+l;
    let a=f[s]<<BigInt(Math.max(0,diff+1)),b=f[q]<<BigInt(Math.max(0,-diff-1));
    const gap=a>b?a-b:b-a;if(!gap)throw Error('equal dyadic factorial heads');outer[direction]++;
    for(let M=2;BigInt(M)*gap<(a>b?a:b);M*=2){
      if(!Number.isSafeInteger(M))throw Error('unsafe minimum');
      const P=p0*BigInt(M),Q=q0*BigInt(M);
      if(a*(P+1n)*(Q-2n)<b*P*Q && b*(Q+1n)*(P-2n)<a*P*Q)cases.push([s,t,M,diff]);
    }
   }
  }
 }
 return {eligible,outer,cases};
}

function independentBand() {
 const f=[1n],length=[1];for(let n=1;n<=4007;n++){f.push(f[n-1]*BigInt(n));length.push(f[n].toString(2).length);}
 const cases=[],eligible=[0,0],cache=new Map(); function upper(d,n,m){let key=d+'-'+n+'-'+m;if(cache.has(key))return cache.get(key);let tr=1n,s=1n,q=1n;
for(let j=1;j<=Math.min(n,4);j++){const b=BigInt(m*(d+n-j))*((1n<<BigInt(j))-1n)*(1n<<BigInt(n-j));tr*=((1n<<BigInt(n-j+1))-1n);s=s*b+tr;q*=b}if(n>4){s=s*BigInt(m-1)+tr;q*=BigInt(m-1)}cache.set(key,[s,q]);return [s,q]}

 for(let t=3;t<=3999;t+=2)for(let s=3;s<=4005;s+=2) {
  const q=t+2;if(s%3===1 || s===q || s>=2*q||q>=2*s||Math.max(s,t)<=2001||Math.min(s,t)>2001)continue;
  eligible[s>2001?0:1]++;const j0=length[q]-1-length[s],p0=BigInt(s),q0=BigInt(q);
  for(let j=j0-2;j<=j0+2;j++){
   const a=f[s]<<BigInt(Math.max(0,j+1)),b=f[q]<<BigInt(Math.max(0,-j-1));
   if(a*(q0-1n)>b*q0 || b*(p0-1n)>a*p0)continue;
   const delta=a>b?a-b:b-a;if(!delta)throw Error('equal odd part');
   for(let m=2;BigInt(m)*delta<(a>b?a:b);m*=2){
    let [su,sv]=upper(1,s,m),[tu,tv]=upper(3,t,m),ll=BigInt(s*m),rr=BigInt(q*m);
    if((ll+1n)*tv*a<tu*ll*b&&(rr+1n)*sv*b<su*rr*a)cases.push([s,t,m,j]);
   }
  }
 }
 cases.sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[3]-b[3]||a[2]-b[2]);
 return {cases,eligible};
}
function runDepth(cases,H) {
 const factorial=[1n];for(let n=1;n<=4007;n++)factorial[n]=factorial[n-1]*BigInt(n);
 const rows=[];for(const [s,t,M,j] of cases){
  const q=t+2, a=factorial[s]<<BigInt(Math.max(0,j+1)),b=factorial[q]<<BigInt(Math.max(0,-j-1));
  const shift=BigInt(Math.max(0,Math.max(a.toString(2).length,b.toString(2).length)-H-128)),unit=1n<<shift;
  const heads={[s]:[a>>shift,(a+unit-1n)>>shift],[q]:[b>>shift,(b+unit-1n)>>shift]};
  try {
    const z=replayLargePair(s,q,Math.log2(M),heads,H);
    rows.push([s,t,M,j,H,z.nodes,z.stages.at(-1)[0],z.maxWidth,z.remaining]);
  } catch(e) {if(!String(e).includes('Frontier exceeds budget'))throw e;rows.push([s,t,M,j,H,0,0,0,-1]);}
 }
 return rows;
}
function solveBand(saved) {
 const first=bandLeading(),second=independentBand();
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 if(!same(first.cases,second.cases)||!same(first.eligible,second.eligible))throw Error('independent leading enumeration disagrees');
 const byDepth=new Map();
 for(const row of saved.rows){if(!byDepth.has(row[4]))byDepth.set(row[4],[]);byDepth.get(row[4]).push(row.slice(0,4));}
 const rows=[];for(const [depth,cases] of byDepth)rows.push(...runDepth(cases,depth));
 rows.sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[3]-b[3]||a[2]-b[2]);
 if(!same(rows.map(r=>r.slice(0,4)),first.cases)||rows.some(r=>r[8]!==0))throw Error('case missing or prefix frontier still open');
 const result={eligible:first.eligible,leading_cases:rows.length,cardinality_pairs:new Set(rows.map(r=>r[0]+','+r[1])).size,
  nodes:rows.reduce((s,r)=>s+r[5],0),max_exponent:Math.max(...rows.map(r=>r[6])),max_frontier:Math.max(...rows.map(r=>r[7])),
  remaining:rows.reduce((s,r)=>s+r[8],0),rows};
 if(!same(result,saved))throw Error('recomputed receipt differs');
 return result;
}
module.exports={bandLeading,independentBand,runDepth,solveBand};
if(require.main===module){
 const result=solveBand(require('./cardinality-strip-2001-check.json'));
 const {rows,...summary}=result;console.log(JSON.stringify(summary,null,2));
}
