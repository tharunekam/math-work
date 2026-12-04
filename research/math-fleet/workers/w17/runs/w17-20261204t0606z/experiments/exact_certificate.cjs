/* Exact exhaustive rational certificates for the 16-vertex Vega graph.
 * Research checker, not a Lean theorem or official OMA verification.
 * Vertex indices 0..7 are Sum.inl core indices; 8..15 are Sum.inr outer indices.
 * Given nonnegative integer numerators n_i, weights are n_i / sum(n_i).
 * A mask denotes fully selected vertices; one external pivot is partly selected.
 * Output energies share denominator 4*D^2; pivot residual uses denominator 2*D.
 * This enumerates every feasible extreme half and every independent mask.
 * A finite rational instance never establishes the universal real-weight theorem.
 */
"use strict";
function exactCertificate(nums) {
  const nb=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136];
  if(nums.length!==16) throw Error("sixteen numerators required");
  const w=nums.map(BigInt); if(w.some(x=>x<0n)) throw Error("negative weight");
  const D=w.reduce((s,x)=>s+x,0n);if(D===0n)throw Error("zero total");
  const independent=Array(65536).fill(false); independent[0]=true;
  const mass=Array(65536).fill(0n), inner=Array(65536).fill(0n), g=Array(65536).fill(0n), deg=Array(16).fill(0n);
  for(let i=0;i<16;i++)for(let j=0;j<16;j++)if(nb[i]&(1<<j))deg[i]+=w[j];
  for(let m=1;m<65536;m++){let b=m&-m,i=31-Math.clz32(b),r=m^b;independent[m]=independent[r]&&!(r&nb[i]);mass[m]=mass[r]+w[i];inner[m]=inner[r]+w[i]*mass[r&nb[i]];g[m]=g[r]+w[i]*deg[i];}
  let alpha=0n,am=0,minH=null,minP=null,hm=null,pm=null,count=0;
  for(let m=0;m<65536;m++){
    if(independent[m]&&mass[m]>alpha){alpha=mass[m];am=m;}
    const r=D-2n*mass[m];if(r<0n)continue;
    for(let j=0;j<16;j++){if(m&(1<<j)||r>2n*w[j])continue;count++;
      const h=8n*inner[m]+4n*r*mass[m&nb[j]];
      const p=8n*inner[65535]-8n*g[m]-4n*r*deg[j]+2n*h;
      if(minH===null||h<minH){minH=h;hm=[m,j,r.toString()];}
      if(minP===null||p<minP){minP=p;pm=[m,j,r.toString()];}
    }
  }
  const core=mass[255], balance=w[8]+w[10]+w[12]+w[15]<=w[9]+w[11]+w[13]+w[14];
  const hyp={nonnegative:true,total_one:true,positive01:w[8]+w[9]>0n,positive34:w[11]+w[12]>0n,positive16:w[9]+w[14]>0n,positive47:w[12]+w[15]>0n,balance,density:4n*D*D<50n*inner[65535],independence:5n*alpha<2n*D,all_pair_strict:25n*minP>8n*D*D,core_bound:2n*core<=D};
  return {numerators:w.map(String),denominator:D.toString(),energy_denominator:(4n*D*D).toString(),alpha_numerator:alpha.toString(),alpha_mask:am,min_half_numerator:minH.toString(),half_witness:hm,min_pair_numerator:minP.toString(),pair_witness:pm,feasible_masks:count,hypotheses:hyp,conclusion:25n*minH<=4n*D*D,is_counterexample:Object.values(hyp).every(Boolean)&&25n*minH>4n*D*D};
}

if (typeof module !== "undefined") module.exports = { exactCertificate };
if (typeof require !== "undefined" && require.main === module) {
  const examples = {
    uniform: Array(16).fill(1),
    induced_cycle: [1,0,0,1,0,0,0,0,1,0,0,0,1,1,0,0],
    regular62: [1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1]
  };
  const input = process.argv[2] ? { custom: JSON.parse(process.argv[2]) } : examples;
  const output = {};
  for (const [name, nums] of Object.entries(input)) output[name] = exactCertificate(nums);
  process.stdout.write(JSON.stringify(output, null, 2) + "\n");
}
