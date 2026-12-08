function restrictedProgressions(k,Q=10000,phase=0) {
 const low=-38,cap=20+32*k+16,precision=BigInt(Math.max(256,Math.ceil(cap*0.8)+100)),M=1n<<precision,den=2n*M,S=BigInt(Q);
 function sqrt(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y}}
 const z=sqrt(5n*M*M),F=M+z;if(z*z>5n*M*M||(z+1n)**2n<=5n*M*M)throw Error("bad sqrt");
 const p=[[1n,0n]];
 for(let i=0;i<-low;i++){const [a,b]=p[0];p.unshift([b-a,a])}
 for(let i=0;i<cap;i++){const [a,b]=p.at(-1);p.push([b,a+b])}
 const pool=[[0n,0n],...p],set=new Set, labels=new Map;
 for(let i=0;i<pool.length;i++)for(let j=0;j<pool.length;j++){const s=i-1+low+phase,twoT=j-1+low+phase;if(j>0&&twoT%2!==0)continue;const [a,b]=pool[i],[c,d]=pool[j];const u=2n*b-a+c,v=2n*a+b+d;
   if((v<0n?-v:v)*S>=den)throw Error("field underresolution");
   const num=S*(den*u+F*v);const cell=num>=0n?num/den:-((-num+den-1n)/den);set.add(cell); if(!labels.has(cell))labels.set(cell,[]);labels.get(cell).push([i===0?null:i-1+low,j===0?null:j-1+low])}
 const arr=[...set].sort((a,b)=>a<b?-1:1),L=k-1,LL=BigInt(L);
 const rangeLo=5n*S*LL-8n,rangeHi=(81n*S*LL)/10n+8n;
 const min=(a)=>{let p=0,q=arr.length;while(p<q){const i=(p+q)>>>1;if(arr[i]<a)p=i+1;else q=i}return p};
 let candidates=0;const hist=Array(k).fill(0),wits=[];let good=0;
 for(const y of arr){
   const l=min(y+rangeLo),u=min(y+rangeHi+1n);
   for(let j=l;j<u;j++){const diff=arr[j]-y;candidates++;let pass=true;
     for(let t=1;t<L;t++){const target=y+diff*BigInt(t)/LL,at=min(target-8n);
       if(at>=arr.length||arr[at]>target+8n){hist[t]++;pass=false;break;}}
     if(pass){good++;if(wits.length<8)wits.push({y:String(y),diff:String(diff),rows:Array.from({length:k},(_,u)=>{const target=y+diff*BigInt(u)/LL;let i=min(target-8n),ls=[];for(;i<arr.length&&arr[i]<=target+8n;i++)ls.push(...labels.get(arr[i]));return ls})});}
   }
 }
 return {k,Q,phase,minimum_exponent:low,maximum_relative_exponent:cap,precision_bits:String(precision),centers:arr.length,endpoint_candidates:candidates,failed_first_at_index:hist,accepted_approximate:good,examples:wits};
}
function finiteAP(k,D) {
  const f=[0n,1n],max=BigInt((k-1)*D);while(f.at(-1)<=max)f.push(f.at(-1)+f.at(-2));const K=Math.max(6,f.length+2);while(f.length<=2*K)f.push(f.at(-1)+f.at(-2));
  const S=new Set, lab=new Map;for(let i=2;i<=2*K;i++)for(let j=2;j<=K;j++){const x=f[i]+f[j]**2n;S.add(x);if(!lab.has(x))lab.set(x,[i,j])}
  const a=[...S].sort((a,b)=>a<b?-1:1),ans=[],bound=BigInt(D);let possible=0;
  for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){const d=a[j]-a[i];if(d>bound)break;possible++;
   let t=2;for(;t<k;t++)if(!S.has(a[i]+BigInt(t)*d))break;
   if(t===k)ans.push({base:String(a[i]),step:String(d),rows:Array.from({length:k},(_,h)=>lab.get(a[i]+BigInt(h)*d))});
  }
  return {length:k,max_step:D,K,rectangle:[2*K,K],distinct_shifts:a.length,candidate_pairs:possible,progressions:ans};
}
function classifyUnrestricted() {
  const seven=finiteAP(7,30000000),six=finiteAP(6,30000000);
  const phases=[0,1].map(p=>restrictedProgressions(7,10000,p));
  if(seven.progressions.length || phases.some(p=>p.accepted_approximate||p.failed_first_at_index.slice(4).some(Boolean)))throw Error("seven-term chord");
  const sixPhases=[0,1].map(p=>restrictedProgressions(6,100000,p));
  const templates=[
    [[[-1,2],[1,-2]],[[3,-2]],[[4,-2]],[[1,6]],[[3,6],[5,2]],[[4,6]]],
    [[[-1,-1]],[[1,3]],[[3,3]],[[4,3]],[[5,-1]],[[0,7]]]];
  for(const p of sixPhases)if(p.accepted_approximate!==1||JSON.stringify(p.examples[0].rows)!==JSON.stringify(templates[p.phase]))throw Error("six-term chords");
  const F=[0,1];while(F.at(-1)<=60000000)F.push(F.at(-1)+F.at(-2));
  const expected=[[2,1],[2,5],[6,8],[33,13]];
  for(let n=5;F[n+2]<=30000000;n++)expected.push([n%2?F[n-1]+F[(n-1)/2]**2:F[n+1]+F[(n-2)/2]**2,F[n+2]]);
  const sort=(a,b)=>a[1]-b[1]||a[0]-b[0];
  if(JSON.stringify(expected.sort(sort))!==JSON.stringify(six.progressions.map(o=>[Number(o.base),Number(o.step)]).sort(sort)))throw Error("small classification");
  return {positive_indices_without_eligibility:true,maximum_length:6,small:seven,large:phases,finite_six:six.progressions,six_phases:sixPhases,all_small_six:expected,exit:0};
}
if(require.main===module)console.log(JSON.stringify(classifyUnrestricted(),null,2));
module.exports={classifyUnrestricted,restrictedProgressions,finiteAP};
