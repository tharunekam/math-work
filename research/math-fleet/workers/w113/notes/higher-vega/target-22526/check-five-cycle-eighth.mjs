// Original five-cycle neighbourhoods indexed cyclically. This independent check uses only integers.
let N = 10;
const C = Array.from({length:5},(_,i)=>(1<<((i+1)%5))|(1<<((i+4)%5)));
const types=Array.from({length:32},(_,m)=>m).filter(m=>C.every((r,i)=>!(m>>i&1)||!(m&r)));
const subset=(a,b)=>!(a&~b), bitcount=m=>m.toString(2).replaceAll('0','').length;
const labels=types.map(t=>C.flatMap((r,i)=>subset(t,r)?[i]:[]));
const directed=[];
for(let i=0;i<5;i++)for(const step of [1,4]) {
  const j=(i+2*step)%5,k=(i+3*step)%5;
  const u=Array(5).fill(0);u[i]=u[j]=2;u[k]=1;
  const cost=t=>u.reduce((s,z,a)=>s+z*(t>>a&1),0);
  if(cost(C[i])!==0||cost(C[j])!==1||cost(C[k])!==2||u.reduce((s,z,a)=>s+z*cost(C[a]),0)!==4)throw Error('incorrect sharp half');
  const label=labels.map(L=>L.reduce((x,y)=>score(y)>score(x)?y:x));
  function score(l){return 2*Number(l===i)+Number(l===j);}
  directed.push({i,j,k,label,order:[i,j,k,(i+4*step)%5,(i+step)%5],u,cost:types.map(cost),scores:label.map(score)});
}
for(let h=0;h<types.length;h++){
  const observed=directed.reduce((s,r)=>s+r.scores[h],0),k=bitcount(types[h]);
  if(observed!==[20,10,6][k])throw Error('wrong ten-direction mean');
}
const disjoint=types.map(r=>types.map(q=>!(r&q)));
let profiles=0,high=0,low=0,strictLow=0,equalities=0;
function check(w) {
 profiles++;
 let best=null,max=-1;
 for(const r of directed){const s=r.scores.reduce((a,x,t)=>a+x*w[t],0);if(s>max){best=r;max=s;}}
 const completion=Array(5).fill(0);
 for(let t=0;t<types.length;t++)completion[best.label[t]]+=w[t];
 const e0=w[0],e1=types.reduce((s,t,j)=>s+(bitcount(t)===1?w[j]:0),0);
 const M=5*max-3*N;
 if(M<2*e1+7*e0)throw Error('joint class estimate');
 const large=directed.find(r=>2*(completion[r.i]+completion[r.j])>=N && completion[r.i]>=completion[r.j]);
 const r=large||best;
 const occupancy=Array(types.length).fill(0);
 let rest=N;
 for(const l of r.order){for(let a=0;a<types.length;a++)if(best.label[a]===l){
   occupancy[a]=Math.min(2*w[a],rest);rest-=occupancy[a];
 }}
 if(rest)throw Error('true half mass');
 const mix=occupancy.reduce((s,y,a)=>s+y*r.cost[a],0); // denominator 20N.
 if(large){high++;if(2*mix>N || 28*mix*N+5*N*N>=24*N*N)throw Error('heavy nonedge tangent or eighth-radius correction');return;}
 low++;
 if(5*mix>2*(2*N-M))throw Error('mixed tangent');
 let self=0;for(let x=0;x<types.length;x++)for(let y=0;y<types.length;y++)if(disjoint[x][y])self+=occupancy[x]*occupancy[y]; // denominator 4N².
 const i=completion[r.i],j=completion[r.j];
 // Universal original-edge majorant, including every ordered pair touching an exceptional vertex.
 if(self>8*j*(N/2-i-j)+4*N*(e0+e1))throw Error('quadratic remainder');
 // The physical refinement permits at most one additional genuine class for every one-neighbor vertex.
 const good=Array(5).fill(0);let p=0,extra=0,empty=0;
 for(let a=0;a<types.length;a++){if(bitcount(types[a])===2)good[best.label[a]]+=occupancy[a];else{p+=occupancy[a];if(types[a]===0)empty+=occupancy[a];}}
 for(let a=0;a<types.length;a++)if(bitcount(types[a])===1) {
   const l=best.label[a],escape=Array.from({length:5},(_,k)=>k).filter(k=>!(C[l]>>k&1)&&!(types[a]&C[k]));
   if(escape.length!==1)throw Error('a one-neighbor site has multiple offending genuine classes');
   extra+=occupancy[a]*good[escape[0]];
 }
 if(completion.some(t=>45*t>9*N+8*M))throw Error('maximum completed class');
 const refined=8*j*(N-2*i-2*j)+4*extra+4*empty*(N-p)+p*p;
 const effective=Math.min(refined,N*N);
 const capcost=28*mix*N+5*effective,capbound=24*N*N;
 if(capcost>capbound || (capcost===capbound && (e0+e1||completion.some(t=>5*t!==N))))throw Error('1/8 interpolation or strictness');
 const cost=125*mix*N+25*self,bound=104*N*N;
 if(cost>bound)throw Error('2/27 original interpolation');
 if(cost===bound){if(e0+e1||completion.some(t=>5*t!==N))throw Error('unexpected equality');equalities++;}
 else strictLow++;
}
const composition=Array(11).fill(0);
function walk(i,remaining){if(i===10){composition[10]=remaining;check(composition);return;}for(let x=0;x<=remaining;x++){composition[i]=x;walk(i+1,remaining-x);}}
walk(0,N);
const coarse={profiles,high,low,strictLow,equalities};
N=25;
const clean=C.map(m=>types.indexOf(m)), single=i=>types.indexOf(1<<i), W=Array(11).fill(0);
let secondProfiles=0;
function fine(i,rem) {
 if(i<4){for(let t=0;t<=rem;t++){W[clean[i]]=t;fine(i+1,rem-t);}return;}
 W[clean[4]]=rem;
 check(W);secondProfiles++;
 for(let j=0;j<5;j++)if(W[clean[j]]>0)for(const l of [0,single((j+1)%5),single((j+4)%5)]) {
  W[clean[j]]--;W[l]++;check(W);secondProfiles++;W[l]--;W[clean[j]]++;
 }
}
fine(0,N);
console.log(JSON.stringify({C5_neighborhood_types:types,directed_original_halves:directed.length,coarse_denominator:10,all_coarse_type_mass_compositions:coarse.profiles,fine_denominator:25,fine_profiles_including_single_exception:secondProfiles,total_checked:profiles,heavy_nonedge:high,three_class_fills:low,strict_three_class_checks:strictLow,balanced_equality_profiles:equalities,tau_numerator:1,tau_denominator:8},null,2));
