// Rotation-normalized circular subsets. The power-m projection on an angle
// j on the N-grid is simply m*j mod N. Distinct angular cosets are counted
// from this projection; subgroup closure is tested on the full difference set.
export function verify(limit=22){
 const card=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
 let total=0,small=0,single=0,pair=0;const sample=[];
 for(let N=3;N<=limit;N++){
  const full=2**N-1;
  for(let S=1;S<=full;S+=2){
   const h=card(S);let Q=1;for(let e=1;2*e<=N;e++){const shifted=((S<<e)&full)|(S>>>(N-e));if(S&shifted)Q|=(1<<e)|(1<<(N-e));}
   const t=card(Q);total++;if(15*t>23*h)continue;small++;
   let group=0;if(N%t===0)for(let j=0;j<N;j+=N/t)group|=1<<j;
   if(group===Q){single++;continue;}
   if(t%3!==0)throw Error('missing factor three');const m=t/3,cosets=new Set();
   for(let j=0;j<N;j++)if(S&(1<<j))cosets.add(m*j%N);
   if(cosets.size!==2||N%m!==0)throw Error('bad phase charts');
   let U=0;for(let j=0;j<N;j++)if(cosets.has(m*j%N))U|=1<<j;
   if(card(U)!==2*m||(S&~U)!==0||23*(2*m-h)>m)throw Error('incorrect missing-site bound');
   let fullQ=1;for(let d=1;2*d<=N;d++)if(U&(((U<<d)&full)|(U>>>(N-d))))fullQ|=(1<<d)|(1<<(N-d));
   if(fullQ!==Q)throw Error('geometric chord spectrum differs');pair++;
   if(sample.length<14)sample.push({N,h,t,m,S});
  }
 }
 const examples=[];for(const m of [23,46,69,92,115]){const N=4*m,hole=m/23,phases=[0,1],B=new Set();
  for(let i=0;i<m;i++)for(const c of phases)if(c===1||i>=hole)B.add(4*i+c);
  const Q=new Set();for(const x of B)for(const y of B)Q.add((x-y+N)%N);
  if(Q.size!==3*m||23*B.size!==15*Q.size||2*m-B.size!==hole)throw Error('boundary example');
  examples.push({N,h:B.size,t:Q.size,m,missing:hole});}
 return {grids_through:limit,tested:total,qualified:small,single_group:single,two_phases:pair,samples:sample,larger_sharp_examples:examples};
}
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('verify_two_phase.mjs'))console.log(JSON.stringify(verify(),null,2));
