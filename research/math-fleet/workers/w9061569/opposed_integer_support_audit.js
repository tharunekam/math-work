function runAudit(){
  const L=240,S=L*L;
  const counts={residues:0,nearest_integer_checks:0,support_planes:0,general_supports:0,uniform_rational_checks:0,sharp_integral_ledgers:0,first_support_ledgers:0,second_support_ledgers:0,quarter_residue_ledgers:0,near_optimum:null,graph_controls:0,graph_trace_checks:0,actual_integral_support_checks:0};
  function ck(b,m){if(!b)throw Error(m)}
  const C=(k,p)=>k*(k*k-1)/3*S+4*k*(k%2?p:L/2-p)**2;
  for(let p=0;p<=L/2;p++){
    counts.residues++;
    let ds=[];for(let a=-101;a<=101;a++)ds.push((a*L-p)**2);ds.sort((a,b)=>a-b);
    let total=0;
    let A1=4*(L-p)**2,B1=4*S-8*p*L,A2=4*(L+p)**2,B2=4*S+24*p*L;
    for(let k=1;k<=100;k++){
      total+=4*ds[k-1];ck(C(k,p)===total,"nearest integer energy");counts.nearest_integer_checks++;
      ck(C(k,p)>=A1*k-B1&&C(k,p)>=A2*k-B2,"two support planes");counts.support_planes+=2;
      for(let m=1;m<=12;m++){const a=C(m+1,p)-C(m,p),b=m*a-C(m,p);ck(b>=0&&C(k,p)>=a*k-b,"general support");counts.general_supports++;}
    }
    // Rational weaker uniform bound 233/500, including all endpoints.
    ck(500*(A2-3*S/2)>=233*B2,"uniform rational");counts.uniform_rational_checks++;
    let first=B1>0&&(A1-3*S/2)*B2>=(A2-3*S/2)*B1;
    let A=first?A1:A2,B=first?B1:B2,m=first?1:2;
    let u=A-3*S/2;
    // Exact rational optimum at each residue: mixture of consecutive sizes.
    const n=2*B, countSmall=2*((m+1)*u-B),countLarge=2*(B-m*u);
    ck(countSmall>=0&&countLarge>=0&&m*countSmall+(m+1)*countLarge===n,"sharp counts");
    let bucket=new Map(),h=12*L+p;
    function add(x,c){bucket.set(x,(bucket.get(x)||0)+c)}
    for(const [k,count] of [[m,countSmall],[m+1,countLarge]]){
      let start=12-Math.floor((k-1)/2);
      for(let j=0;j<k;j++)for(let sg of [-1,1])add(sg*(j%2?-1:1)*(start+j),count/2);
    }
    let trace=0n,E=0n;
    for(let [x,c] of bucket){trace+=BigInt(x)*BigInt(c);E+=4n*BigInt((Math.abs(x)*L-h)**2)*BigInt(c)}
    ck(trace===0n&&E===BigInt(n)*BigInt(3*S/2),"sharp energy");
    let ss=[];
    for(let a of [-1,1]){let match=0;for(let [x,c] of bucket)match+=Math.min(c,bucket.get(a-x)||0);ss.push(n-match);}
    ck(ss[0]===2*u&&ss[1]===2*u,"sharp matching");
    counts.sharp_integral_ledgers++;if(first)counts.first_support_ledgers++;else counts.second_support_ledgers++;
    if(p===L/4){ck(40*u===19*B,"quarter residue");counts.quarter_residue_ledgers++}
    if(p===2*L/5){ck(680*u===317*B,"two fifth residue");counts.near_optimum={numerator:317,denominator:680}}
  }
  // Actual C4-free star and windmill unions; all component spectra integral.
  // Exact adjacency trace and codegree checks; reference h need not equal min degree.
  let state=98217;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n};
  for(let j=0;j<100;j++){
    let A=[],roots=[];
    const v=()=>{A.push([]);return A.length-1};
    const e=(a,b)=>{A[a].push(b);A[b].push(a)};
    for(let z=0;z<1+rnd(4);z++){let m=3+rnd(7),c=v();if(rnd(2)){
      for(let t=0;t<m*m;t++)e(c,v());roots.push(m,-m,...Array(m*m-1).fill(0));
    }else{
      let t=m*(m-1)/2;for(let i=0;i<t;i++){let a=v(),b=v();e(c,a);e(c,b);e(a,b)}roots.push(m,1-m,...Array(t-1).fill(1),...Array(t).fill(-1));
    }}
    let pairs=new Set();for(const a of A)for(let i=0;i<a.length;i++)for(let k=i+1;k<a.length;k++){let id=Math.min(a[i],a[k])*A.length+Math.max(a[i],a[k]);ck(!pairs.has(id),"actual C4");pairs.add(id)}
    const tr=k=>roots.reduce((s,x)=>s+BigInt(x)**BigInt(k),0n);
    ck(roots.length===A.length&&tr(1)===0n&&tr(2)===BigInt(A.reduce((s,x)=>s+x.length,0))&&tr(4)===BigInt(A.reduce((s,x)=>s+2*x.length*x.length-x.length,0)),"actual trace");
    counts.graph_controls++;counts.graph_trace_checks++;
    roots.sort((a,b)=>b-a);roots.shift();roots=roots.filter(x=>Math.abs(x)>2);
    const bucket=new Map();for(const x of roots)bucket.set(x,(bucket.get(x)||0)+1);
    const ss=[-1,1].map(a=>roots.length-[...bucket].reduce((s,[x,c])=>s+Math.min(c,bucket.get(a-x)||0),0));
    ck((ss[0]+ss[1])%2===0,"path number parity");
    const P=(ss[0]+ss[1])/2;
    for(let p of [0,L/8,L/4,2*L/5,L/2]){
      const h=5*L+p,E=roots.reduce((s,x)=>s+4*(Math.abs(x)*L-h)**2,0);
      const A1=4*(L-p)**2,B1=4*S-8*p*L,A2=4*(L+p)**2,B2=4*S+24*p*L;
      ck(E>=A1*roots.length-B1*P&&E>=A2*roots.length-B2*P,"actual supporting planes");counts.actual_integral_support_checks+=2;
    }
  }
  return counts;
}
console.log(JSON.stringify(runAudit(),null,2));
