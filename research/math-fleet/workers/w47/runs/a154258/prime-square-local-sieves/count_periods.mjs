// Exact finite-period count; Node.js >=18. No external packages.
const evaluate = (primes)=>{
const M=primes.reduce((a,b)=>a*b,1), residues=[];let x=0,y=1;
do{residues.push(x);const next=(x+y)%M;x=y;y=next}while(x!==0||y!==1);
const L=residues.length, mass=8*L*L/9;
if(L%3||mass>=2**32)throw Error('mass');
const wt=new Uint32Array(M);for(let s=0;s<L;s++){const fs=residues[s];for(let t=0;t<L;t++){if(s%3===0&&t%3===0)continue;const ft=residues[t];wt[(fs+(ft*ft)%M)%M]++}}
for(const q of primes){const step=M/q;for(let r=0;r<step;r++){let total=0;for(let i=r;i<M;i+=step)total+=wt[i];for(let i=r;i<M;i+=step)wt[i]=total-wt[i]}}
const phi=primes.reduce((a,b)=>a*(b-1),1);let min=[Infinity,Infinity],max=[-1,-1],mins=[[],[]],maxs=[[],[]],mult=[[0,0],[0,0]],sum=0;
for(let a=0;a<M;a++){let p=a%2,v=wt[a];sum+=v;if(v<min[p]){min[p]=v;mins[p]=[];mult[p][0]=0}if(v===min[p]){if(mins[p].length<12)mins[p].push(a);mult[p][0]++}
if(v>max[p]){max[p]=v;maxs[p]=[];mult[p][1]=0}if(v===max[p]){if(maxs[p].length<12)maxs[p].push(a);mult[p][1]++}}
if(sum!==phi*mass)throw Error('mass mismatch '+sum+' '+phi*mass);
return {primes,M,L,eligible_pairs:mass,total:sum,min,max,min_example:mins,max_example:maxs,extremal_count:mult};
};
const primes=[2,3,5,7,11,13,17,19];
const records=[];
for(let n=3;n<=primes.length;n++) records.push(evaluate(primes.slice(0,n)));
process.stdout.write(JSON.stringify(records,null,2)+"\n");
