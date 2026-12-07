// Exact finite controls for the two complementary local rows and the robust all-arity tail.
function run() {
  const assert = (b,s) => { if (!b) throw Error(s); };
  const phase = [0,0,1,1,2,2];
  const edges=[];
  for(let i=0;i<6;i++)for(let j=0;j<i;j++)if(phase[i]!==phase[j])edges.push([i,j]);
  const weights=[[1,1,1,1,1,1],[1,2,3,4,5,6],[3,1,4,2,7,2],[2,5,6,2,5,1]];
  let graphCount=0, comparisons=0, distinguished=0, tailTests=0;
  for(let e=0;e<1<<edges.length;e++){
    const adj=Array(6).fill(0);for(let j=0;j<edges.length;j++)if((e>>j)&1){const [v,w]=edges[j];adj[v]|=1<<w;adj[w]|=1<<v;}
    if(edges.some(([v,w])=>(adj[v]>>w&1)&&(adj[v]&adj[w])))continue;
    graphCount++;
    for(const w of weights){
      const mass = bits=>w.reduce((sum,x,i)=>sum+((bits>>i&1)*x),0);
      for(let a=0;a<3;a++)for(let b=0;b<3;b++)if(a!==b){
        const c=3-a-b,B=3<<(2*b);
        for(let x=2*a;x<=2*a+1;x++)for(let y=2*a;y<=2*a+1;y++)if(x!==y){
          const localDifference=(adj[x]^adj[y])&B;
          for(let z=2*c;z<=2*c+1;z++){
            comparisons++;if(!(adj[x]>>z&1)||(adj[y]>>z&1))continue;
            const common=adj[z]&adj[y]&B;
            assert((common&~localDifference)===0,'common neighbor escapes distinguishing row');
            assert(mass(localDifference)>=mass(common),'false directed separation');distinguished++;
          }
        }
      }
      const W=mass(63), min=Math.min(...adj.map(mass)),a3=Math.max(0,W-3*min);
      for(let m=1;m<=8;m++)for(let seed=1;seed<=8;seed++){
        let state=seed+19*m;const marks=Array(6).fill(0);for(let k=0;k<3*m;k++){
          state=(state*1721+17)%65521;marks[state%6]++;}
        let outside=0,upper=0;
        for(let v=0;v<6;v++){const j=marks.reduce((s,d,i)=>s+d*(adj[v]>>i&1),0);
          if(j!==m)outside+=w[v];if(j>m)upper+=w[v];}
        assert(outside<=m*a3+(2*m+1)*upper,'exceptional incidence budget');
        assert(a3+3*outside<=(3*m+1)*(a3+3*upper),'total row shortfall');tailTests++;
      }
    }
  }
  let binTests=0,maxHits=0;
  for(let eta=1;eta<=31;eta++)for(let b=0;b<=eta;b++)for(let z=-6*eta;z<=6*eta;z++){
    let hits=0;for(let j=-12;j<=12;j++){const t=j*eta;if(z>=t-b&&z<=t+eta+2*b)hits++;}
    assert(hits<=5,'summed bin multiplicity');maxHits=Math.max(maxHits,hits);binTests++;
  }
  const cInv=10n**1103n,K=2n+24n*cInv;
  assert(16n<18n-1n && 5n*18n<6n*17n,'uniform margin');
  const choose=(n,k)=>{let p=1n;for(let j=1;j<=k;j++)p=p*BigInt(n-j+1)/BigInt(j);return p;};
  const bounds=[3,4].map(m=>{const r=choose(2*m,m),Q=choose(3*m,m);
    assert(r%2n===0n,'complement pairing');
    return {m,pairs:Number(r/2n),normal_quotient_digits:(Q*K**(r/2n)).toString().length};});
  return {status:'verified',trianglefree_local_graphs:graphCount,local_row_comparisons:comparisons,
    distinguished_vertex_controls:distinguished,marked_tail_integer_controls:tailTests,
    closed_bin_overlap_controls:binTests,maximum_closed_bin_multiplicity:maxHits,
    normal_host_bounds:bounds,rounded_nine_residual_normal_quotient_digits:(18n*K**3n).toString().length};
}
console.log(JSON.stringify(run(),null,2));
