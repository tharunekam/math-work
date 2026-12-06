"use strict";
function run() {
  function assert(ok,msg){if(!ok)throw Error(msg);}
  function mod(x){return (x%3+3)%3;}
  function put(map,p,c){const k=p.join(",");map.set(k,mod((map.get(k)||0)+c));}
  function rank(A,d) {
    let rows=A.map(r=>r.map(BigInt)),rank=0;
    for(let c=0;c<d;c++){const p=rows.findIndex((row,i)=>i>=rank&&row[c]!==0n);if(p<0)continue;
      [rows[p],rows[rank]]=[rows[rank],rows[p]];
      for(let i=rank+1;i<rows.length;i++){const a=rows[i][c],b=rows[rank][c];rows[i]=rows[i].map((z,j)=>b*z-a*rows[rank][j]);}
      rank++;
    }return rank;
  }
  function pass(points,counts,signed,u) {
    const m=counts.reduce((s,v)=>s+v,0),d=points[0].length,z=Array(d).fill(0),P=[[z,mod(-u)]];
    for(let i=0;i<points.length;i++)if(signed[i])P.push([points[i],signed[i]]);
    const D=new Map();for(const [v,c]of P)for(const [w,e]of P)put(D,v.map((x,i)=>x+w[i]),c*e);
    for(let i=0;i<points.length;i++)put(D,points[i].map(x=>2*x),-counts[i]);
    D.delete(z.join(","));if([...D.values()].some(x=>x!==0))return false;
    const r=rank(points.filter((v,i)=>counts[i]),d);
    assert(m>=3*r-2,"unconditional bound");if(u)assert(m>=3*r,"visible origin bound");
    return true;
  }
  let residueSystems=0,compatible=0,sharp=0;
  const shapes=[[[1,0],[0,1],[1,1],[1,-1]],[[-1,0],[0,-1],[1,0],[0,1]],
    [[1,0],[2,0],[3,0],[0,1]],[[1,0,0],[0,1,0],[0,0,1],[1,1,1]],
    [[1,0,0],[0,1,0],[0,0,1],[-1,-1,0]]];
  const opts=[];for(let n=0;n<=3;n++){for(const a of new Set(Array.from({length:n+1},(_,j)=>mod(n-2*j))))opts.push([n,a]);}
  for(const V of shapes)for(const x of opts)for(const y of opts)for(const z of opts)for(const t of opts)for(let u=0;u<3;u++) {
    const data=[x,y,z,t];residueSystems++;if(pass(V,data.map(x=>x[0]),data.map(x=>x[1]),u))compatible++;
  }
  for(let r=1;r<=15;r++) {
    const V=Array.from({length:r},(_,i)=>Array.from({length:r},(_,j)=>Number(i===j)));
    for(const u of [0,1,2]){
      const n=Array(r).fill(3),s=Array(r).fill(0);
      if(!u){n[0]=1;s[0]=1;}
      assert(pass(V,n,s,u),"sharp residue construction");
      assert(n.reduce((a,b)=>a+b)===(u?3*r:3*r-2),"sharp cardinality");sharp++;
    }
  }
  const f=[1n];for(let i=1;i<=90;i++)f.push(BigInt(i)*f[i-1]);
  let sizeTests=0;
  for(let n=3;n<=13;n+=2)for(let x=3;x<=100;x++)for(let m=1;m<=61;m+=2) {
    if(m===n+2)continue;const B=n*x+f[n+2].toString(2).length;
    const high=m>=n+4,N=high?2n*f[m]/f[n+2]:f[n+2]/(2n*f[m]);
    for(let R=1;R<=x;R++)if((1n<<BigInt(R))<=N&&m*R<=B) {
      if(high)assert(R*R<=B*B.toString(2).length,"square-root minimum bound");
      else assert(R<=f[n+2].toString(2).length,"bounded smaller cardinality");
      sizeTests++;
    }
  }
  return {status:"passed",signed_group_ring_residue_systems:residueSystems,compatible_nonconstant_coefficients:compatible,
    sharp_examples_only_modulo_three:sharp,leading_minimum_integer_checks:sizeTests};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));

